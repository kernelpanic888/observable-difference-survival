import Witness
namespace TMI.Value
variable {B I X A O P : Type}

def ExactCount (S : B → Prop) (n : Nat) :=
  ∃ l : List B, l.Nodup ∧ (∀ b, b ∈ l ↔ S b) ∧ l.length = n

theorem transport {S : B → Prop} {T : I → Prop} {n : Nat} (h : ExactCount S n)
    (f : B → I) (inj : ∀ b c, S b → S c → f b = f c → b = c)
    (onto : ∀ i, T i ↔ ∃ b, S b ∧ f b = i) : ExactCount T n := by
  obtain ⟨l,nd,mem,len⟩ := h
  refine ⟨l.map f,?_,?_,by simpa using len⟩
  · apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun {b c} hb hc ne eq =>
      ne (inj b c ((mem b).mp hb) ((mem c).mp hc) eq)) nd
  · intro i
    simp only [List.mem_map,mem,onto i]

theorem disjoint_sum (S : I → B → Prop) (n : I → Nat)
    (each : ∀ i, ExactCount (S i) (n i))
    (unique : ∀ i j b, S i b → S j b → i = j)
    (is : List I) (nd : is.Nodup) :
    ExactCount (fun b => ∃ i ∈ is, S i b) (is.map n).sum := by
  induction is with
  | nil => exact ⟨[],by simp,by simp,by simp⟩
  | cons i is ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨l,nl,ml,el⟩ := each i
    obtain ⟨r,nr,mr,er⟩ := ih tail
    refine ⟨l ++ r,List.nodup_append.mpr ⟨nl,nr,?_⟩,?_,by simp [el,er]⟩
    · rintro b hb _ hc rfl
      obtain ⟨j,hj,h⟩ := (mr b).mp hc
      exact fresh ((unique i j b ((ml b).mp hb) h) ▸ hj)
    · intro b
      simp only [List.mem_append,ml,mr,List.mem_cons]
      grind

theorem const_sum (l : List X) (n : Nat) :
    (l.map (fun _ => n)).sum = l.length * n := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [ih,Nat.add_mul,Nat.add_comm]

def Assign (opts : I → List X) (is : List I) (base : I → X) (g : I → X) :=
  (∀ i, i ∈ is → g i ∈ opts i) ∧ (∀ i, i ∉ is → g i = base i)

theorem product_aux (opts : I → List X) (hn : ∀ i, (opts i).Nodup)
    (is : List I) (nd : is.Nodup) (base : I → X) :
    ExactCount (Assign opts is base) (is.map (fun i => (opts i).length)).prod := by
  classical
  induction is generalizing base with
  | nil =>
    refine ⟨[base],by simp,?_,by simp⟩
    intro g
    simp [Assign,funext_iff]
  | cons i is ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    let put := fun (x : X) (j : I) => if j = i then x else base j
    have h := disjoint_sum (fun x => Assign opts is (put x))
      (fun _ => (is.map (fun j => (opts j).length)).prod)
      (fun x => ih tail (put x)) (by
        intro x y g hx hy
        simpa [put] using (hx.2 i fresh).symm.trans (hy.2 i fresh)) (opts i) (hn i)
    rw [const_sum] at h
    rw [List.map_cons,List.prod_cons]
    have eq : Assign opts (i::is) base = (fun g => ∃ x ∈ opts i, Assign opts is (put x) g) := by
      funext g
      apply propext
      constructor
      · rintro ⟨a,b⟩
        refine ⟨g i,a i (by simp),fun j hj => a j (by simp [hj]),?_⟩
        intro j hj
        by_cases e : j = i
        · simp [put,e]
        · simpa [put,e] using b j (by simp [e,hj])
      · rintro ⟨x,hx,a,b⟩
        constructor
        · intro j hj
          rcases List.mem_cons.mp hj with rfl|m
          · rw [b _ fresh]; simpa [put]
          · exact a j m
        · intro j hj
          simp at hj
          simpa [put,hj.1] using b j hj.2
    rw [eq]; exact h

theorem product_count [Inhabited X] (opts : I → List X) (hn : ∀ i, (opts i).Nodup)
    (is : List I) (nd : is.Nodup) (all : ∀ i, i ∈ is) :
    ExactCount (fun g : I → X => ∀ i, g i ∈ opts i) (is.map (fun i => (opts i).length)).prod := by
  simpa [show Assign opts is (fun _ => default) = (fun g => ∀ i, g i ∈ opts i) by funext g; simp [Assign,all]] using product_aux opts hn is nd (fun _ => default)
end TMI.Value
