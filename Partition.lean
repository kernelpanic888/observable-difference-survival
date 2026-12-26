import BinaryBase

namespace TMI.Value
variable {X O P : Type}

structure Layout (r : X → O) (p : O → P) where
  rows : O → List X
  idle : List O
  active : List O
  ds : List P
  hrows : ∀ u x, x ∈ rows u ↔ r x = u
  hne : ∀ u, rows u ≠ []
  nd : ∀ u, (rows u).Nodup
  no : (idle ++ active).Nodup
  cover : ∀ u, u ∈ idle ++ active
  act : ∀ u, u ∈ active ↔ ∃ v, p u = p v ∧ u ≠ v
  nds : ds.Nodup
  blocks : ∀ d, d ∈ ds ↔ ∃ u ∈ active, p u = d

variable {r : X → O} {p : O → P}


theorem layout_nodup (L : Layout r p) :
    ((L.idle ++ L.active).flatMap L.rows).Nodup := by
  suffices h : ∀ us : List O, us.Nodup → (us.flatMap L.rows).Nodup from h _ L.no
  intro us nd
  induction us with
  | nil => simp
  | cons u us ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨L.nd u,ih tail,?_⟩
    rintro x hx _ hy rfl
    obtain ⟨v,hv,hx'⟩ := List.mem_flatMap.mp hy
    have e := ((L.hrows v x).mp hx').symm.trans ((L.hrows u x).mp hx)
    exact fresh (e ▸ hv)

theorem layout_all (L : Layout r p) : ∀ x, x ∈ (L.idle ++ L.active).flatMap L.rows := by
  intro x
  exact List.mem_flatMap.mpr ⟨r x,L.cover _,(L.hrows _ x).mpr rfl⟩

theorem layout_le (L : Layout r p) :
    (L.idle ++ L.active).length ≤ ((L.idle ++ L.active).flatMap L.rows).length := by
  suffices h : ∀ us : List O, us.length ≤ (us.flatMap L.rows).length from h _
  intro us
  induction us with
  | nil => simp
  | cons u us ih =>
    have pos := List.length_pos_iff.mpr (L.hne u)
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    omega

/- Selection from a finite cover, with repetitions removed. -/
theorem layout_select {B : Type} (xs : List B) (S : B → Prop) :
    ∃ ys : List B, ys.Nodup ∧ ∀ x, x ∈ ys ↔ x ∈ xs ∧ S x := by
  classical
  induction xs with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨ys,hy,mem⟩ := ih
    by_cases keep : S x ∧ x ∉ ys
    · refine ⟨x::ys,List.nodup_cons.mpr ⟨keep.2,hy⟩,?_⟩
      intro z
      simp only [List.mem_cons,mem]
      grind
    · refine ⟨ys,hy,?_⟩
      intro z
      rw [mem,List.mem_cons]
      grind

theorem layout_exists (r : X → O) (p : O → P) (xs : List X)
    (all : ∀ x, x ∈ xs) (onto : ∀ u, ∃ x, r x = u) : Nonempty (Layout r p) := by
  classical
  have full (u : O) : u ∈ xs.map r := by
    obtain ⟨x,hx⟩ := onto u
    exact List.mem_map.mpr ⟨x,all x,hx⟩
  let activeAt := fun u => ∃ v, p u = p v ∧ u ≠ v
  obtain ⟨idle,ni,mi⟩ := layout_select (xs.map r) (fun u => ¬ activeAt u)
  obtain ⟨active,na,ma⟩ := layout_select (xs.map r) activeAt
  obtain ⟨ds,nd,md⟩ := layout_select (active.map p) (fun _ => True)
  let pick := fun u => layout_select xs (fun x => r x = u)
  let rows := fun u => Classical.choose (pick u)
  have mem (u : O) (x : X) : x ∈ rows u ↔ r x = u := by
    exact ((Classical.choose_spec (pick u)).2 x).trans (and_iff_right (all x))
  refine ⟨⟨rows,idle,active,ds,mem,?_,fun u => (Classical.choose_spec (pick u)).1,
    List.nodup_append.mpr ⟨ni,na,?_⟩,?_,?_,nd,?_⟩⟩
  · intro u e
    obtain ⟨x,hx⟩ := onto u
    have h := (mem u x).mpr hx
    simp [e] at h
  · rintro u hu _ hv rfl
    exact ((mi u).mp hu).2 ((ma u).mp hv).2
  · intro u
    simp only [List.mem_append,mi,ma,full,true_and]
    exact (Classical.em (activeAt u)).symm
  · intro u
    simpa only [full,true_and] using ma u
  · intro d
    simpa only [and_true,List.mem_map] using md d

end TMI.Value

