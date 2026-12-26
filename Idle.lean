import Profile

namespace TMI.Value
variable {X A : Type}

/- The prefix can leave a trailing bit unread. Its continuation only
   inspects later rows, so no complete run can have such a suffix. -/
def Stays (S : X × A → Prop) (d : LogTree X A) :=
  ∀ l c, c ∈ logTrace l d → S c

theorem stays_probe {S : X × A → Prop} {x : X} {a : A} {d e : LogTree X A}
    (c : S (x,a)) (z : Stays S d) (o : Stays S e) : Stays S (probe x a d e) := by
  intro l q h
  simp only [probe,logTrace,List.mem_cons] at h
  rcases h with rfl|h
  · exact c
  · split at h
    · exact o l _ h
    · exact z l _ h

theorem stays_any {S : X × A → Prop} (cs : List (X × A))
    (ok : ∀ c ∈ cs, S c) : Stays S (anyOne cs) := by
  induction cs with
  | nil => simp [Stays,anyOne,logTrace]
  | cons c cs ih =>
    obtain ⟨x,a⟩ := c
    rw [anyOne]
    apply stays_probe (ok _ (by simp)) (ih fun c h => ok c (List.mem_cons_of_mem _ h))
    simp [Stays,logTrace]

theorem stays_scan {S : X × A → Prop} (x : X) (last : A) (trim : Bool)
    (k : A → List (X × A) → LogTree X A) (front : List A)
    (ok : ∀ a ∈ front ++ [last], S (x,a))
    (cont : ∀ a suffix, (∀ c ∈ suffix, S c) → Stays S (k a suffix)) :
    Stays S (firstHitRow x last trim k front) := by
  induction front with
  | nil =>
    rw [firstHitRow]
    split
    · simp [Stays,logTrace]
    apply stays_probe (ok last (by simp)) _ (cont last [] (by simp))
    simp [Stays,logTrace]
  | cons a front ih =>
    have tail : ∀ c ∈ front ++ [last], S (x,c) :=
      fun c h => ok c (List.mem_cons_of_mem _ h)
    rw [firstHitRow]
    apply stays_probe (ok a (by simp)) (ih tail)
    apply cont
    intro q h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    exact tail v hv

theorem stays_play {S : X × A → Prop} (front : List A) (last : A)
    (us : List X) (pending : List (X × A)) (B : List A → Prop)
    (ok : ∀ u ∈ us, ∀ a ∈ front ++ [last], S (u,a))
    (suff : ∀ c ∈ pending, S c) : Stays S (play front last us pending B) := by
  induction us generalizing pending B with
  | nil =>
    rw [play]
    split
    · exact stays_any pending suff
    · simp [Stays,logTrace]
  | cons u us ih =>
    rw [play]
    apply stays_scan _ _ _ _ _ (ok u (by simp))
    intro a suffix tail
    apply ih _ _ (fun x h => ok x (List.mem_cons_of_mem _ h))
    intro c hc
    exact (List.mem_append.mp hc).elim (tail c) (suff c)

theorem stays_idle {S : X × A → Prop} (front : List A) (last : A)
    (idle : List X) (d : LogTree X A)
    (ok : ∀ u ∈ idle, ∀ a ∈ front ++ [last], S (u,a))
    (after : Stays S d) : Stays S (idlePrefix front last d idle) := by
  induction idle with
  | nil => exact after
  | cons u us ih =>
    rw [idlePrefix]
    apply stays_scan _ _ _ _ _ (ok u (by simp))
    exact fun _ _ _ => ih (fun x h => ok x (List.mem_cons_of_mem _ h))


theorem idle_row_pc (x : X) (front : List A) (last : A) (d : LogTree X A)
    (cs : List (X × A)) (b : Bool) (n i t : Nat) (ne : cs ≠ [])
    (nd : (stripe x (front ++ [last]) ++ cs).Nodup)
    (inside : Stays (fun c => c ∈ cs) d) (h : PC cs d b n (i+1) t) :
    PC (stripe x (front ++ [last]) ++ cs)
      (firstHitRow x last false (fun _ _ => d) front) b n i t := by
  induction front with
  | nil =>
    have fresh := (List.nodup_cons.mp nd).1
    have z : PC cs (.leaf false) b 0 i t := pcLeaf ne _
    simpa [firstHitRow,stripe] using pcProbe fresh z h
  | cons a front ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have miss : (x,last) ∉ cs := by
      intro hc
      have mem : (x,last) ∈ stripe x (front ++ [last]) := by simp [stripe]
      exact (List.nodup_append.mp tail).2.2 _ mem _ hc rfl
    have o : PC (stripe x (front ++ [last]) ++ cs) d b 0 (i+1) t := by
      apply pcEmpty
      intro e l run
      exact miss (inside l _ (run.2.2.2 (x,last) (by simp [stripe])))
    exact pcProbe fresh (ih tail) o

theorem idle_pc (front : List A) (last : A) (idle active : List X)
    (B : List A → Prop) (b : Bool) (n i t : Nat) (nonempty : active ≠ [])
    (nd : (grid (idle ++ active) (front ++ [last])).Nodup)
    (h : PC (grid active (front ++ [last])) (play front last active [] B)
      b n (i + idle.length) t) :
    PC (grid (idle ++ active) (front ++ [last]))
      (idlePrefix front last (play front last active [] B) idle) b n i t := by
  induction idle generalizing i with
  | nil => exact h
  | cons u us ih =>
    let cs := grid (us ++ active) (front ++ [last])
    change (stripe u (front ++ [last]) ++ cs).Nodup at nd
    have ne : cs ≠ [] := by
      obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ nonempty
      have mem : (v,last) ∈ cs := by simp [cs,hv]
      exact List.ne_nil_of_mem mem
    rw [idlePrefix]
    apply idle_row_pc u front last _ cs b n i t ne nd
    · apply stays_idle
      · intro x hx a ha
        exact (grid_mem _ _ _ _).mpr ⟨List.mem_append_left _ hx,ha⟩
      · apply stays_play
        · intro x hx a ha
          exact (grid_mem _ _ _ _).mpr ⟨List.mem_append_right _ hx,ha⟩
        · simp
    · apply ih (i+1) (List.nodup_append.mp nd).2.1
      rw [show i + 1 + us.length = i + (u::us).length by simp; omega]
      exact h

end TMI.Value
