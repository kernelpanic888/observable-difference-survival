import Profile
namespace TMI.Value
variable {X A : Type}

/- A nonempty suffix has one complete run of each colour. -/
theorem pcAny (cs : List (X × A)) (ne : cs ≠ []) (nd : cs.Nodup) (b : Bool) (i : Nat) :
    PC cs (anyOne cs) b 1 i (i + b.toNat) := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    obtain ⟨x,a⟩ := c
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [anyOne]
    by_cases h : cs = []
    · subst cs
      rw [anyOne]
      cases b
      · exact pcProbe (n:=1) (m:=0) fresh (pcDone _ (fun _ => rfl))
          (pcEmpty (by simp [Runs,logAnswer]))
      · exact pcProbe (n:=0) (m:=1) fresh (pcEmpty (by simp [Runs,logAnswer]))
          (pcDone _ (fun _ => rfl))
    · exact pcProbe fresh (ih h tail) (pcLeaf h true)

def HeadWords (cs : List A) (S : A → List A → Prop) (w : List A) :=
  ∃ a ∈ cs, ∃ v, S a v ∧ a::v = w

theorem countHead (S : A → List A → Prop) (a : A) {n : Nat}
    (h : ExactCount (S a) n) : ExactCount (HeadWords [a] S) n := by
  refine transport h (List.cons a) (by simp) ?_
  intro w
  simp [HeadWords]

/- Counting a row. Earlier hits leave a nonempty suffix. At the final
   column the count can vanish because the query itself is omitted. -/
theorem pcRow (x : X) (last : A) (front : List A) (rest : List (X × A))
    (trim : Bool) (k : A → List (X × A) → LogTree X A) (S : A → List A → Prop)
    (b : Bool) (i t : Nat) (nd : (stripe x (front ++ [last]) ++ rest).Nodup)
    (na : (front ++ [last]).Nodup)
    (tr : trim = true ↔ rest = []) (skip : rest = [] → ∀ v, ¬ S last v)
    (hit : ∀ a suf, (a = last ↔ suf = []) →
      (suf ++ rest) ≠ [] → (suf ++ rest).Nodup →
      ∃ n, ExactCount (S a) n ∧ PC (suf ++ rest) (k a suf) b n (i+1) t) :
    ∃ n, ExactCount (HeadWords (front ++ [last]) S) n ∧
      PC (stripe x (front ++ [last]) ++ rest) (firstHitRow x last trim k front) b n i t := by
  induction front with
  | nil =>
    change ((x,last)::rest).Nodup at nd
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    simp only [List.nil_append,firstHitRow]
    by_cases h : rest = []
    · rw [if_pos (tr.mpr h)]
      exact ⟨0,countHead S last (countZero (skip h)),pcLeaf (by simp [stripe]) false⟩
    · rw [if_neg (mt tr.mp h)]
      obtain ⟨n,c,p⟩ := hit last [] (by simp) h tail
      exact ⟨n,countHead S last c,by
        simpa [stripe] using pcProbe fresh (pcLeaf (b:=b) (i:=i) (t:=t) h false) p⟩
  | cons a as ih =>
    change ((x,a)::(stripe x (as ++ [last]) ++ rest)).Nodup at nd
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨outside,nas⟩ := List.nodup_cons.mp na
    obtain ⟨n,c,p⟩ := ih tail nas
    have ne : a ≠ last := by intro e; exact outside (by simp [e])
    obtain ⟨m,c',p'⟩ := hit a (stripe x (as ++ [last])) (by simp [ne,stripe]) (by simp [stripe]) tail
    refine ⟨n+m,countPlus c (countHead S a c') ?_ ?_,pcProbe fresh p p'⟩
    · rintro w ⟨j,hj,v,_,rfl⟩ ⟨l,hl,v',_,eq⟩
      simp only [List.mem_singleton] at hl
      cases eq
      exact outside (hl ▸ hj)
    · intro w
      simp only [HeadWords,List.cons_append,List.mem_cons]
      grind


def Tokens (n : Nat) (last : A) (pending : List (X × A)) (B : List A → Prop)
    (w : List A) :=
  w.length = n ∧ B w ∧ (pending ≠ [] ∨ w ≠ List.replicate n last)

theorem tokenStep (n : Nat) (last : A) (pending : List (X × A)) (B : List A → Prop)
    (a : A) (suf : List (X × A)) (eq : a = last ↔ suf = []) :
    Tokens n last (suf ++ pending) (fun v => B (a::v)) =
      (fun v => Tokens (n+1) last pending B (a::v)) := by
  funext v
  simp [Tokens,List.replicate_succ,← eq]
  <;> grind

theorem tokenHead (n : Nat) (last : A) (pending : List (X × A)) (B : List A → Prop)
    (as : List A) (all : ∀ a, a ∈ as) :
    HeadWords as (fun a v => Tokens (n+1) last pending B (a::v)) =
      Tokens (n+1) last pending B := by
  funext w
  cases w with
  | nil => simp [HeadWords,Tokens]
  | cons a v => simp [HeadWords,all]

theorem pcPlay (front : List A) (last : A) (na : (front ++ [last]).Nodup)
    (all : ∀ a, a ∈ front ++ [last]) (xs : List X) (pending : List (X × A))
    (B : List A → Prop) (b : Bool) (i : Nat)
    (ne : grid xs (front ++ [last]) ++ pending ≠ [])
    (nd : (grid xs (front ++ [last]) ++ pending).Nodup) :
    ∃ n, ExactCount (Tokens xs.length last pending B) n ∧
      PC (grid xs (front ++ [last]) ++ pending) (play front last xs pending B)
        b n i (i + xs.length + b.toNat) := by
  classical
  induction xs generalizing pending B i with
  | nil =>
    change pending ≠ [] at ne
    change pending.Nodup at nd
    rw [play]
    by_cases test : B []
    · rw [if_pos test]
      refine ⟨1,⟨[[]],by simp,?_,rfl⟩,pcAny pending ne nd b i⟩
      intro w
      cases w <;> simp [Tokens,test,ne]
    · rw [if_neg test]
      refine ⟨0,countZero ?_,pcLeaf ne true⟩
      intro w
      cases w <;> simp [Tokens,test]
  | cons x xs ih =>
    let as := front ++ [last]
    let r := grid xs as ++ pending
    have e : grid (x::xs) as ++ pending = stripe x as ++ r := by
      change (stripe x as ++ grid xs as) ++ pending = _
      rw [List.append_assoc]
    have er : r = [] ↔ xs = [] ∧ pending = [] := by
      simp only [r,List.append_eq_nil_iff]
      have h : grid xs as = [] ↔ xs = [] := by
        cases xs with
        | nil => simp [grid]
        | cons y ys =>
          have hy : (y,last) ∈ grid (y::ys) as := (grid_mem _ _ _ _).mpr ⟨by simp,all _⟩
          simp [List.ne_nil_of_mem hy]
      rw [h]
    rw [e] at nd ⊢
    rw [play,List.length_cons,← tokenHead xs.length last pending B as all]
    refine pcRow x last front r _ _ _ b i _ nd na (by simp [er]) ?_ ?_
    · intro hr v hv
      obtain ⟨hx,hp⟩ := er.mp hr
      have len := hv.1
      simp [hx] at len
      simp [Tokens,hx,hp,len] at hv
    · intro a suf eq hn hnd
      have perm : (suf ++ r).Perm (grid xs as ++ (suf ++ pending)) := by
        simpa [r,List.append_assoc] using
          (List.perm_append_comm (l₁:=suf) (l₂:=grid xs as)).append_right pending
      have hn' : grid xs as ++ (suf ++ pending) ≠ [] := by
        intro nil
        have len := perm.length_eq
        rw [nil] at len
        exact hn (List.length_eq_zero_iff.mp len)
      obtain ⟨n,c,p⟩ := ih (suf ++ pending) (fun v => B (a::v)) (i+1) hn' (perm.nodup hnd)
      rw [tokenStep _ _ _ _ _ _ eq] at c
      refine ⟨n,c,?_⟩
      rw [show i + (xs.length + 1) + b.toNat = i+1+xs.length+b.toNat by omega]
      exact pcPerm perm.symm p


theorem tokenCount (xs : List X) (last : A) (B : List A → Prop) {N n : Nat}
    (len : ∀ w, B w → w.length = xs.length)
    (marked : B (List.replicate xs.length last)) (size : ExactCount B N)
    (c : ExactCount (Tokens xs.length last ([] : List (X × A)) B) n) :
    n = N-1 := by
  let w := List.replicate xs.length last
  have one : ExactCount (fun v => v = w) 1 := ⟨[w],by simp,by simp,rfl⟩
  have sum : ExactCount B (n+1) := by
    refine countPlus c one ?_ ?_
    · rintro _ h rfl
      exact h.2.2.elim (fun h => h rfl) (fun h => h rfl)
    · intro v
      by_cases e : v = w
      · subst v
        simp [w,marked]
      simp [Tokens,show v ≠ List.replicate xs.length last from e,e]
      exact fun h => len v h
  obtain ⟨ys,nd,cover,sz⟩ := sum
  have := cube_exact_length size ys nd cover
  omega

end TMI.Value
