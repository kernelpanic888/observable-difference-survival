import TreeDefs

namespace TMI.Value
variable {X A : Type}

/- The scans use only the test for an unknown entry, so these semantics
   also hold when an observed entry is true. -/
theorem probe_answer (x : X) (a : A) (zero one : LogTree X A) (l : Log X A) :
    logAnswer l (probe x a zero one) =
      if l x a = none then logAnswer l one else logAnswer l zero := by
  cases h : l x a <;> simp [probe,logAnswer,h]

theorem any_one_exact (cs : List (X × A)) (l : Log X A) :
    logAnswer l (anyOne cs) = true ↔ ∃ c ∈ cs, l c.1 c.2 = none := by
  induction cs with
  | nil => simp [anyOne,logAnswer]
  | cons c cs ih =>
    obtain ⟨x,a⟩ := c
    by_cases h : l x a = none
    · simp [anyOne,probe_answer,h,logAnswer]
    · simp [anyOne,probe_answer,h,ih]

theorem rows_ok_step (x : X) (xs : List X) (l : Log X A) :
    RowsOK (x::xs) l ↔ (∃ a, l x a = none) ∧ RowsOK xs l := by
  simp [RowsOK]

theorem scan_no_hit (front : List A) (last : A) (x : X) (trim : Bool)
    (k : A → List (X × A) → LogTree X A) (l : Log X A)
    (miss : ¬∃ a, l x a = none) :
    logAnswer l (firstHitRow x last trim k front) = false := by
  have no (a : A) : l x a ≠ none := fun h => miss ⟨a,h⟩
  induction front with
  | nil => cases trim <;> simp [firstHitRow,probe_answer,no,logAnswer]
  | cons a as ih => simp [firstHitRow,probe_answer,no,ih]

theorem scan_first_split (as : List A) (x : X) (l : Log X A)
    (hit : ∃ a ∈ as, l x a = none) :
    ∃ pre a tail, as = pre ++ a :: tail ∧ (∀ b ∈ pre, l x b ≠ none) ∧ l x a = none := by
  induction as with
  | nil => simp at hit
  | cons b bs ih =>
    by_cases hb : l x b = none
    · exact ⟨[],b,bs,rfl,by simp,hb⟩
    · have hbs : ∃ a ∈ bs, l x a = none := by simpa [hb] using hit
      obtain ⟨pre,a,tail,e,miss,ha⟩ := ih hbs
      exact ⟨b::pre,a,tail,by simp [e],by simpa [hb] using miss,ha⟩

/- Omitting the last probe is valid when taking its one-branch would
   reject anyway. The rest of the scan still stops at the first one. -/
theorem scan_first_answer (front : List A) (last : A) (x : X) (trim : Bool)
    (k : A → List (X × A) → LogTree X A) (l : Log X A)
    (safe : trim = true → logAnswer l (k last []) = false)
    (pre : List A) (a : A) (tail : List A) (eq : front ++ [last] = pre ++ a :: tail)
    (miss : ∀ b ∈ pre, l x b ≠ none) (hit : l x a = none) :
    logAnswer l (firstHitRow x last trim k front) = logAnswer l (k a (stripe x tail)) := by
  induction pre generalizing front with
  | nil =>
    cases front with
    | nil =>
      simp at eq
      obtain ⟨rfl,rfl⟩ := eq
      cases trim <;> simp [firstHitRow,probe_answer,hit,stripe,logAnswer,safe]
    | cons b bs =>
      simp at eq
      obtain ⟨rfl,rfl⟩ := eq
      simp [firstHitRow,probe_answer,hit]
  | cons b pre ih =>
    cases front with
    | nil =>
      have len := congrArg List.length eq
      simp at len
    | cons d ds =>
      simp at eq
      obtain ⟨rfl,eq⟩ := eq
      simp at miss
      simp [firstHitRow,probe_answer,miss.1,ih ds eq miss.2]

theorem idle_exact (front : List A) (last : A) (all : ∀ a, a ∈ front ++ [last])
    (idle : List X) (d : LogTree X A) (l : Log X A) :
    logAnswer l (idlePrefix front last d idle) = true ↔ RowsOK idle l ∧ logAnswer l d = true := by
  induction idle with
  | nil => simp [idlePrefix,RowsOK]
  | cons x xs ih =>
    rw [idlePrefix,rows_ok_step]
    by_cases hit : ∃ a, l x a = none
    · obtain ⟨a,ha⟩ := hit
      obtain ⟨pre,b,tail,eq,miss,hb⟩ := scan_first_split _ x l ⟨a,all a,ha⟩
      rw [scan_first_answer _ _ _ _ _ _ (by simp) pre b tail eq miss hb,ih]
      simp [show ∃ a, l x a = none from ⟨a,ha⟩]
    · rw [scan_no_hit _ _ _ _ _ _ hit]
      simp [hit]


theorem single_empty (B : List A → Prop) (l : Log X A) :
    (∃ w, B w ∧ SingleWord [] w l) ↔ B [] := by
  constructor
  · rintro ⟨w,hw,sw⟩
    cases w with
    | nil => exact hw
    | cons => simp [SingleWord] at sw
  · intro h
    exact ⟨[],h,by simp [SingleWord]⟩

/- Once the first unknown a has been found, the row can be a singleton
   exactly when the deferred suffix contains no further unknown. -/
theorem single_step (x : X) (xs : List X) (l : Log X A) (B : List A → Prop)
    (pre : List A) (a : A) (tail : List A)
    (nd : (pre ++ a :: tail).Nodup) (all : ∀ b, b ∈ pre ++ a :: tail)
    (miss : ∀ b ∈ pre, l x b ≠ none) (hit : l x a = none) :
    (∃ w, B w ∧ SingleWord (x::xs) w l) ↔
      (¬∃ c ∈ stripe x tail, l c.1 c.2 = none) ∧
        ∃ w, B (a::w) ∧ SingleWord xs w l := by
  have fresh := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
  constructor
  · rintro ⟨w,hw,sw⟩
    cases w with
    | nil => simp [SingleWord] at sw
    | cons b ws =>
      rw [SingleWord] at sw
      obtain rfl := (sw.1 a).mp hit
      refine ⟨?_,ws,hw,sw.2⟩
      rintro ⟨c,hc,one⟩
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
      exact fresh (((sw.1 b).mp one) ▸ hb)
  · rintro ⟨no,ws,hw,sw⟩
    refine ⟨a::ws,hw,?_⟩
    rw [SingleWord]
    refine ⟨?_,sw⟩
    intro b
    constructor
    · intro one
      rcases List.mem_append.mp (all b) with h|h
      · exact False.elim (miss b h one)
      · rcases List.mem_cons.mp h with e|m
        · exact e
        · exact False.elim (no ⟨(x,b),List.mem_map.mpr ⟨b,m,rfl⟩,one⟩)
    · rintro rfl
      exact hit

theorem play_trim_safe (front : List A) (last : A) (xs : List X) (pending : List (X × A))
    (B : List A → Prop)
    (hw : pending = [] → B (List.replicate (xs.length + 1) last)) (l : Log X A)
    (trim : (xs.isEmpty && pending.isEmpty) = true) :
    logAnswer l (play front last xs ([] ++ pending) (fun w => B (last::w))) = false := by
  simp at trim
  obtain ⟨rfl,rfl⟩ := trim
  have h : B [last] := hw rfl
  simp [play,h,anyOne,logAnswer]

theorem play_pending (front : List A) (last : A) (nd : (front ++ [last]).Nodup)
    (all : ∀ a, a ∈ front ++ [last]) (active : List X) (pending : List (X × A))
    (B : List A → Prop)
    (hw : pending = [] → B (List.replicate active.length last)) (l : Log X A) :
    logAnswer l (play front last active pending B) = true ↔
      RowsOK active l ∧ ((∃ c ∈ pending, l c.1 c.2 = none) ∨ ¬∃ w, B w ∧ SingleWord active w l) := by
  induction active generalizing pending B with
  | nil =>
    rw [single_empty]
    by_cases h : B []
    · simp [play,h,any_one_exact,RowsOK]
    · simp [play,h,logAnswer,RowsOK]
  | cons x xs ih =>
    rw [play,rows_ok_step]
    by_cases one : ∃ a, l x a = none
    · obtain ⟨a,ha⟩ := one
      obtain ⟨pre,b,tail,eq,miss,hb⟩ := scan_first_split _ x l ⟨a,all a,ha⟩
      have hw' : stripe x tail ++ pending = [] → B (b :: List.replicate xs.length last) := by
        intro hempty
        simp [stripe] at hempty
        obtain ⟨rfl,rfl⟩ := hempty
        have el : last = b := by simpa using congrArg List.getLast? eq
        subst b
        simpa [List.replicate_succ] using hw rfl
      rw [scan_first_answer _ _ _ _ _ _ (play_trim_safe front last xs pending B hw l)
        pre b tail eq miss hb,ih _ _ hw']
      rw [single_step x xs l B pre b tail (eq ▸ nd) (fun c => eq ▸ all c) miss hb]
      have hrow : ∃ a, l x a = none := ⟨a,ha⟩
      simp only [hrow,true_and,List.mem_append]
      grind
    · rw [scan_no_hit _ _ _ _ _ _ one]
      simp [one]

theorem play_exact (front : List A) (last : A) (nd : (front ++ [last]).Nodup)
    (all : ∀ a, a ∈ front ++ [last]) (active : List X) (B : List A → Prop)
    (hw : B (List.replicate active.length last)) (l : Log X A) :
    logAnswer l (play front last active [] B) = true ↔ WordTest active B l := by
  simpa [WordTest] using play_pending front last nd all active [] B (fun _ => hw) l

end TMI.Value
