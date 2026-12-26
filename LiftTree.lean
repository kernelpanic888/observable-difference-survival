import BinaryBase

/- Replacing each compressed query by a short-circuit conjunction.
   The head of the source list is tested last. -/
namespace TMI.Value
variable {X O A : Type}

def rowValue (l : Log X A) (a : A) : List X → Option Bool
  | [] => none
  | x::xs => if rowValue l a xs = none then
      (if l x a = none then none else some false) else some false

def squeeze (rows : O → List X) (l : Log X A) : Log O A :=
  fun u a => rowValue l a (rows u)

theorem rowValue_none (l : Log X A) (a : A) (xs : List X) :
    rowValue l a xs = none ↔ ∀ x ∈ xs, l x a = none := by
  induction xs with
  | nil => simp [rowValue]
  | cons x xs ih =>
    simp only [rowValue,List.forall_mem_cons,← ih]
    split <;> simp_all

theorem squeeze_binary (rows : O → List X) (l : Log X A) :
    BinaryLog (squeeze rows l) := by
  intro u a
  unfold squeeze
  cases rows u with
  | nil => exact .inl rfl
  | cons x xs => unfold rowValue; split <;> simp <;> exact Classical.em _

theorem squeeze_may (r : X → O) (rows : O → List X)
    (hrows : ∀ u x, x ∈ rows u ↔ r x = u) (l : Log X A) (hl : BinaryLog l) (u : O) (a : A) :
    squeeze rows l u a = none ↔ MayAt r l u a := by
  simp only [squeeze,rowValue_none,hrows,MayAt]
  constructor
  · intro h x hx; simp [h x hx]
  · intro h x hx; exact (hl x a).resolve_right (h x hx)

def probeBlock (a : A) : List X → (Option Bool → LogTree X A) → LogTree X A
  | [], k => k none
  | x::xs, k => probeBlock a xs (fun v =>
      if v = none then
        .read x a (fun t => k (if t = none then none else some false))
      else k (some false))

def liftTree (rows : O → List X) : LogTree O A → LogTree X A
  | .leaf b => .leaf b
  | .read u a k => probeBlock a (rows u) (fun v => liftTree rows (k v))

theorem probeBlock_answer (l : Log X A) (a : A) (xs : List X)
    (k : Option Bool → LogTree X A) :
    logAnswer l (probeBlock a xs k) = logAnswer l (k (rowValue l a xs)) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    rw [probeBlock,ih,rowValue]
    split <;> rfl

theorem lift_answer (rows : O → List X) (l : Log X A) (d : LogTree O A) :
    logAnswer l (liftTree rows d) = logAnswer (squeeze rows l) d := by
  induction d with
  | leaf => rfl
  | read u a k ih => rw [liftTree,probeBlock_answer,ih]; rfl

def reached (l : Log X A) (a : A) (z : X) : List X → Prop
  | [] => False
  | x::xs => reached l a z xs ∨ (z = x ∧ rowValue l a xs = none)

theorem reached_mem {l : Log X A} {a : A} {z : X} {xs : List X}
    (h : reached l a z xs) : z ∈ xs := by
  induction xs with
  | nil => exact False.elim h
  | cons x xs ih =>
    rw [reached] at h
    exact List.mem_cons.mpr (h.elim (fun t => .inr (ih t)) (fun t => .inl t.1))

theorem reached_all {l : Log X A} {a : A} {xs : List X}
    (hh : ∀ x ∈ xs, l x a = none) (z : X) (hz : z ∈ xs) :
    reached l a z xs := by
  induction xs with
  | nil => cases hz
  | cons x xs ih =>
    have tail := (List.forall_mem_cons.mp hh).2
    rw [reached]
    exact (List.mem_cons.mp hz).elim (fun e => .inr ⟨e,(rowValue_none _ _ _).mpr tail⟩)
      (fun m => .inl (ih tail m))

theorem probeBlock_trace (l : Log X A) (a : A) (xs : List X)
    (k : Option Bool → LogTree X A) (z : X) (b : A) :
    (z,b) ∈ logTrace l (probeBlock a xs k) ↔
      (b = a ∧ reached l a z xs) ∨ (z,b) ∈ logTrace l (k (rowValue l a xs)) := by
  induction xs generalizing k with
  | nil => simp [probeBlock,reached,rowValue]
  | cons x xs ih =>
    rw [probeBlock,ih,rowValue,reached]
    split <;> grind [logTrace]

theorem lift_trace (rows : O → List X) (l : Log X A) (d : LogTree O A) (z : X) (b : A) :
    (z,b) ∈ logTrace l (liftTree rows d) ↔
      ∃ u, (u,b) ∈ logTrace (squeeze rows l) d ∧ reached l b z (rows u) := by
  induction d with
  | leaf => simp [liftTree,logTrace]
  | read u a k ih =>
    rw [liftTree,probeBlock_trace,logTrace,ih]
    simp only [List.mem_cons,Prod.mk.injEq,squeeze]
    grind

def Ready (rows : O → List X) (l : Log X A) :=
  ∀ u a x, x ∈ rows u → reached l a x (rows u)

theorem lift_visits (r : X → O) (rows : O → List X)
    (hrows : ∀ u x, x ∈ rows u ↔ r x = u) (hne : ∀ u, rows u ≠ [])
    (us : List O) (all : ∀ u, u ∈ us) (as : List A) (allA : ∀ a, a ∈ as)
    (l : Log X A) (d : LogTree O A) :
    visitsAll (grid (us.flatMap rows) as) (liftTree rows d) l = true ↔
      visitsAll (grid us as) d (squeeze rows l) = true ∧ Ready rows l := by
  classical
  have every (x : X) : x ∈ us.flatMap rows :=
    List.mem_flatMap.mpr ⟨r x, all _, (hrows _ x).mpr rfl⟩
  simp only [visitsAll, decide_eq_true_eq, Prod.forall, grid_mem, every, all, allA,
    and_self, true_implies, lift_trace]
  constructor
  · intro h
    have hh (u : O) (a : A) (x : X) (hx : x ∈ rows u) :
        (u,a) ∈ logTrace (squeeze rows l) d ∧ reached l a x (rows u) := by
      obtain ⟨v,hv,hr⟩ := h x a
      have eq := ((hrows u x).mp hx).symm.trans ((hrows v x).mp (reached_mem hr))
      exact eq.symm ▸ And.intro hv hr
    refine ⟨?_,fun u a x hx => (hh u a x hx).2⟩
    intro u a
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (hne u)
    exact (hh u a x hx).1
  · rintro ⟨h,hr⟩ x a
    exact ⟨r x,h _ _,hr _ _ _ ((hrows _ _).mpr rfl)⟩

/- On a full path the head of each source list stores the compressed bit.
   Every other source cell in that column is unknown. -/
noncomputable def expandRows (r : X → O) (rows : O → List X) (z : Log O A) : Log X A := by
  classical
  exact fun x a => if (rows (r x)).head? = some x then z (r x) a else none

theorem ready_tail (rows : O → List X) (l : Log X A) (ready : Ready rows l)
    (nd : ∀ u, (rows u).Nodup) (u : O) (x : X) (xs : List X) (eq : rows u = x::xs)
    (a : A) : ∀ y ∈ xs, l y a = none := by
  have rd := ready u a x (by simp [eq])
  have nx := nd u
  rw [eq,reached] at rd
  rw [eq,List.nodup_cons] at nx
  exact (rowValue_none _ _ _).mp (rd.resolve_left (fun h => nx.1 (reached_mem h))).2

theorem ready_head (rows : O → List X) (l : Log X A) (hl : BinaryLog l) (ready : Ready rows l)
    (nd : ∀ u, (rows u).Nodup) (u : O) (x : X) (xs : List X) (eq : rows u = x::xs)
    (a : A) : squeeze rows l u a = l x a := by
  have tail := (rowValue_none l a xs).mpr (ready_tail rows l ready nd u x xs eq a)
  rcases hl x a with h|h <;> simp [squeeze,eq,rowValue,tail,h]

theorem expand_binary (r : X → O) (rows : O → List X) (z : Log O A) (hz : BinaryLog z) :
    BinaryLog (expandRows r rows z) := by
  classical
  intro x a
  unfold expandRows
  split
  · exact hz _ _
  · exact .inl rfl

theorem expand_ready (r : X → O) (rows : O → List X)
    (hrows : ∀ u x, x ∈ rows u ↔ r x = u)
    (nd : ∀ u, (rows u).Nodup) (z : Log O A) :
    Ready rows (expandRows r rows z) := by
  classical
  intro u a y hy
  have hu := nd u
  cases eq : rows u with
  | nil => simp [eq] at hy
  | cons x xs =>
    rw [eq,List.nodup_cons] at hu
    have tail (v : X) (hv : v ∈ xs) : expandRows r rows z v a = none := by
      have rv := (hrows u v).mp (by simp [eq,hv])
      have ne : x ≠ v := fun h => hu.1 (h.symm ▸ hv)
      simp [expandRows,rv,eq,ne]
    rw [eq,List.mem_cons] at hy
    rw [reached]
    exact hy.elim (fun h => .inr ⟨h,(rowValue_none _ _ _).mpr tail⟩)
      (fun h => .inl (reached_all tail y h))

theorem squeeze_expand (r : X → O) (rows : O → List X)
    (hrows : ∀ u x, x ∈ rows u ↔ r x = u) (hne : ∀ u, rows u ≠ [])
    (nd : ∀ u, (rows u).Nodup) (z : Log O A) (hz : BinaryLog z) :
    squeeze rows (expandRows r rows z) = z := by
  classical
  funext u a
  cases eq : rows u with
  | nil => exact False.elim (hne u eq)
  | cons x xs =>
    have rx := (hrows u x).mp (by simp [eq])
    rw [ready_head rows _ (expand_binary r rows z hz) (expand_ready r rows hrows nd z)
          nd u x xs eq a]
    simp [expandRows,rx,eq]

theorem expand_squeeze (r : X → O) (rows : O → List X)
    (hrows : ∀ u x, x ∈ rows u ↔ r x = u)
    (nd : ∀ u, (rows u).Nodup) (l : Log X A) (hl : BinaryLog l) (ready : Ready rows l) :
    expandRows r rows (squeeze rows l) = l := by
  classical
  funext y a
  have mem := (hrows (r y) y).mpr rfl
  cases eq : rows (r y) with
  | nil => simp [eq] at mem
  | cons x xs =>
    rw [eq,List.mem_cons] at mem
    rw [expandRows,ready_head rows l hl ready nd (r y) x xs eq a]
    simp only [eq,List.head?_cons,Option.some.injEq]
    split
    · congr
    · rename_i h
      exact (ready_tail rows l ready nd (r y) x xs eq a y
        (mem.resolve_left (Ne.symm h))).symm


theorem ready_holes_all (xs : List X) (as : List A) (l : Log X A)
    (h : ∀ x ∈ xs, ∀ a, l x a = none) :
    holes (grid xs as) l = (grid xs as).length := by
  have eq : (grid xs as).filter (fun c => (l c.1 c.2).isNone) = grid xs as := by
    apply List.filter_eq_self.mpr
    rintro ⟨x,a⟩ hx
    simp [h x ((grid_mem xs as x a).mp hx).1 a]
  exact congrArg List.length eq

theorem ready_holes_append (cs ds : List (X × A)) (l : Log X A) :
    holes (cs ++ ds) l = holes cs l + holes ds l := by
  simp [holes,List.filter_append]

theorem ready_holes (rows : O → List X) (hne : ∀ u, rows u ≠ [])
    (nd : ∀ u, (rows u).Nodup) (us : List O) (as : List A)
    (l : Log X A) (hl : BinaryLog l) (hr : Ready rows l) :
    holes (grid (us.flatMap rows) as) l + (grid us as).length =
      holes (grid us as) (squeeze rows l) + (grid (us.flatMap rows) as).length := by
  induction us with
  | nil => simp [grid,holes]
  | cons u us ih =>
    cases eq : rows u with
    | nil => exact False.elim (hne u eq)
    | cons x xs =>
      have heq : holes (as.map (fun a => (x,a))) l =
          holes (as.map (fun a => (u,a))) (squeeze rows l) := by
        simp [holes,List.filter_map,Function.comp_def,ready_head rows l hl hr nd u x xs eq]
      have hxs := ready_holes_all xs as l
        (fun y hy a => ready_tail rows l hr nd u x xs eq a y hy)
      have join : grid ((u::us).flatMap rows) as =
          (as.map (fun a => (x,a))) ++ (grid xs as ++ grid (us.flatMap rows) as) := by
        simp [grid,eq,List.flatMap_append]
      have cat : grid (u::us) as = (as.map (fun a => (u,a))) ++ grid us as := rfl
      rw [join,cat]
      simp only [ready_holes_append,List.length_append,List.length_map,heq,hxs]
      omega

theorem lift_full_iff (r : X → O) (rows : O → List X)
    (hrows : ∀ u x, x ∈ rows u ↔ r x = u) (hne : ∀ u, rows u ≠ [])
    (nd : ∀ u, (rows u).Nodup) (us : List O) (all : ∀ u, u ∈ us)
    (as : List A) (allA : ∀ a, a ∈ as) (d : LogTree O A) (b : Bool) (l : Log X A) :
    FullBinary (grid (us.flatMap rows) as) (liftTree rows d) b l ↔
      ∃ z, FullBinary (grid us as) d b z ∧ expandRows r rows z = l := by
  simp only [FullBinary,lift_answer,lift_visits r rows hrows hne us all as allA]
  constructor
  · rintro ⟨hl,ha,hv,hr⟩
    exact ⟨squeeze rows l,⟨squeeze_binary rows l,ha,hv⟩,expand_squeeze r rows hrows nd l hl hr⟩
  · rintro ⟨z,⟨hz,ha,hv⟩,rfl⟩
    rw [squeeze_expand r rows hrows hne nd z hz]
    exact ⟨expand_binary r rows z hz,ha,hv,expand_ready r rows hrows nd z⟩

theorem lift_tight (r : X → O) (rows : O → List X)
    (hrows : ∀ u x, x ∈ rows u ↔ r x = u) (hne : ∀ u, rows u ≠ [])
    (nd : ∀ u, (rows u).Nodup) (us : List O) (all : ∀ u, u ∈ us)
    (as : List A) (allA : ∀ a, a ∈ as) (d : LogTree O A) (N : Nat)
    (ht : TightOn (grid us as) d N us.length) :
    TightOn (grid (us.flatMap rows) as) (liftTree rows d) N
      ((grid (us.flatMap rows) as).length - (grid us as).length + us.length) := by
  intro b
  constructor
  · apply transport (ht b).1 (expandRows r rows) _
      (lift_full_iff r rows hrows hne nd us all as allA d b)
    intro z z' hz hz' eq
    have e := congrArg (squeeze rows) eq
    rwa [squeeze_expand r rows hrows hne nd z hz.1,
         squeeze_expand r rows hrows hne nd z' hz'.1] at e
  · rintro l ⟨hl,ha,hv⟩
    rw [lift_answer] at ha
    obtain ⟨hc,hr⟩ := (lift_visits r rows hrows hne us all as allA l d).mp hv
    have count := (ht b).2 _ ⟨squeeze_binary rows l,ha,hc⟩
    have eq := ready_holes rows hne nd us as l hl hr
    have lower : (grid us as).length ≤ (grid (us.flatMap rows) as).length := by
      rw [grid_length,grid_length]
      apply Nat.mul_le_mul_right
      clear count eq hc hr ha ht hv all
      induction us with
      | nil => simp
      | cons u us ih =>
        have pos := List.length_pos_iff.mpr (hne u)
        simp only [List.flatMap_cons,List.length_append,List.length_cons]
        omega
    omega

end TMI.Value

