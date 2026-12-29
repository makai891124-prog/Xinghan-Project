import FifteenTurnClass

/-!
前三面中两种符号的相同对数，只可能是一或三。第一问、第二问和第四问只需二十二个公共整数。第三问每轮最多再添一个。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Turn

open Faces Q Tree Mean Floor
variable {e t a b c : Border} {i j n m k : Nat} {l r : Path} {L R : Cycle} {v w : Face}
variable {f g : List Frame}
variable {X Y Z : Crowd} {d : Nat}

abbrev FilterRow := Nat → Bool

def pairs : List FilterRow :=
  ((List.range 12).map fun j => dark [rim j])++
  ([P.z,P.b,P.a].map fun p i => !(mixed (faceAt i) p))

def landmarks : List FilterRow :=
  ([6,13,21,24,25,27].map fun k i => decide (i=k))

def basis22 : List FilterRow := dark []::(pairs++landmarks)
def summary (L : Cycle) := basis22++L.map (fun l => dark (l.take 3))
def snap (L : Cycle) (d : Nat) (X : Crowd) :=
  (summary L).map (fun q => tally X q 31%d)
def twinRow (p q : FilterRow) := (List.range 31).all fun i => p i==q i

def dual (l : Path) := l.drop 1 |>.take 1
def outer (s : Frame) : FilterRow := fun i =>
  let m := Faces.turn s.pivot
  !(mixed (faceAt i) (if s.reverse then Faces.turn m else m))

def formula (s : Frame) (i : Nat) : Prop :=
  let l := chart s
  2*(dark (l.take 2) i).toNat+1 =
    (dark (l.take 1) i).toNat+(dark (dual l) i).toNat+(outer s i).toNat

theorem corner_law (x y z : Bool) :
    2*((!(x ^^ y)) && (!(x ^^ z))).toNat+1=
      (!(x ^^ y)).toNat+(!(x ^^ z)).toNat+(!(y ^^ z)).toNat := by
  cases x <;> cases y <;> cases z <;> decide

theorem reverse_last (x y z : Bool) :
    2*((!(x ^^ y)) && (!(x ^^ z))).toNat+1=
      (!(x ^^ y)).toNat+(!(x ^^ z)).toNat+(!(z ^^ y)).toNat := by
  rw [Bool.xor_comm z y,corner_law]

theorem mirrored (x y z : Bool) :
    2*((!(y ^^ x)) && (!(z ^^ x))).toNat+1=
      (!(y ^^ x)).toNat+(!(z ^^ x)).toNat+(!(y ^^ z)).toNat := by
  rw [Bool.xor_comm y x,Bool.xor_comm z x,corner_law]

theorem reversed (x y z : Bool) :
    2*((!(y ^^ x)) && (!(z ^^ x))).toNat+1=
      (!(y ^^ x)).toNat+(!(z ^^ x)).toNat+(!(z ^^ y)).toNat := by
  rw [Bool.xor_comm z y,mirrored]

theorem corners (s : Frame) (i : Nat) : formula s i := by
  obtain ⟨p,t,u,v,w⟩ := s
  cases t <;> cases p <;> cases v <;>
    simp only [formula,chart,dual,outer,Faces.turn,mixed,dark,List.take_succ_cons,
      List.drop_succ_cons,List.drop_zero,List.take_zero,List.all_cons,List.all_nil,
      Border.read,Border.left,Border.right,Bool.not_true,Bool.not_false,Bool.and_true,
      ite_true,ite_false,Bool.false_eq_true] <;>
    first | exact corner_law _ _ _ | exact reverse_last _ _ _
          | exact mirrored _ _ _ | exact reversed _ _ _

theorem fits_outer (s : Frame) : outer s∈basis22 := by
  have h (p : P) : (fun i => !(mixed (faceAt i) p))∈basis22 := by
    cases p <;> simp [basis22,pairs]
  exact h (if s.reverse then Faces.turn (Faces.turn s.pivot) else Faces.turn s.pivot)

end Xinghan.Marked.Listen.Hear.Census.Turn
