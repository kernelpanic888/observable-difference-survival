import BinaryBase
namespace TMI.Value
variable {X A : Type}

/- A one is an unknown entry, a zero is a certified failure. -/
def probe (x : X) (a : A) (zero one : LogTree X A) : LogTree X A :=
  .read x a (fun v => if v.isNone then one else zero)

def anyOne : List (X × A) → LogTree X A
  | [] => .leaf false
  | (x,a)::cs => probe x a (anyOne cs) (.leaf true)

def stripe (x : X) (as : List A) := as.map (fun a => (x,a))

def firstHitRow (x : X) (last : A) (trim : Bool)
    (k : A → List (X × A) → LogTree X A) : List A → LogTree X A
  | [] => if trim then .leaf false else probe x last (.leaf false) (k last [])
  | a::as => probe x a (firstHitRow x last trim k as) (k a (stripe x (as ++ [last])))

noncomputable def play (front : List A) (last : A) :
    List X → List (X × A) → (List A → Prop) → LogTree X A
  | [], pending, B => by
    classical
    exact if B [] then anyOne pending else .leaf true
  | x::xs, pending, B =>
    firstHitRow x last (xs.isEmpty && pending.isEmpty)
      (fun a suffix => play front last xs (suffix ++ pending) (fun w => B (a::w))) front

def idlePrefix (front : List A) (last : A) (d : LogTree X A) : List X → LogTree X A
  | [] => d
  | x::xs => firstHitRow x last false (fun _ _ => idlePrefix front last d xs) front

end TMI.Value
