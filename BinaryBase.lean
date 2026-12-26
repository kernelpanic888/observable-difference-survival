import Cube
import Realize

namespace TMI.Value
variable {X A : Type}

def TightOn (cs : List (X × A)) (d : LogTree X A) (N w : Nat) :=
  ∀ b : Bool, ExactCount (FullBinary cs d b) N ∧
    ∀ l, FullBinary cs d b l → holes cs l = w + b.toNat

def grid (xs : List X) (as : List A) : List (X × A) :=
  xs.flatMap fun x => as.map (fun a => (x,a))

def RowsOK (us : List X) (z : Log X A) := ∀ u ∈ us, ∃ a, z u a = none

def SingleWord : List X → List A → Log X A → Prop
  | [], [], _ => True
  | u::us, a::ws, z => (∀ c, z u c = none ↔ c = a) ∧ SingleWord us ws z
  | _, _, _ => False

def WordTest (us : List X) (B : List A → Prop) (z : Log X A) :=
  RowsOK us z ∧ ¬∃ w, B w ∧ SingleWord us w z

@[simp]
theorem grid_mem (xs : List X) (as : List A) (x : X) (a : A) :
    (x,a) ∈ grid xs as ↔ x ∈ xs ∧ a ∈ as := by
  simp [grid]

theorem grid_nodup {xs : List X} {as : List A} (hx : xs.Nodup) (ha : as.Nodup) :
    (grid xs as).Nodup := by
  induction xs with
  | nil => simp [grid]
  | cons x xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp hx
    refine List.nodup_append.mpr ⟨List.pairwise_map.mpr ?_,ih nd,?_⟩
    · exact ha.imp (fun ne eq => ne (congrArg Prod.snd eq))
    · intro p hp q hq eq
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
      subst q
      exact fresh ((grid_mem xs as x a).mp hq).1

theorem grid_length (xs : List X) (as : List A) :
    (grid xs as).length = xs.length * as.length := by
  induction xs with
  | nil => simp [grid]
  | cons x xs ih =>
    change ((as.map (fun a => (x,a))) ++ grid xs as).length = _
    simp [ih,Nat.add_mul,Nat.add_comm]

end TMI.Value
