import FifteenMeetingAtlas

/-!
用原工程三角面的任意模数积分定理。对正反相同的偏移表，只要每张面恰有一条居中边，第一套检验自动通过。
-/
namespace Xinghan.Marked.Meeting

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Boundary (Color)
open Xinghan.Ten (Face)
open MovingOrigin (Place Chart)

variable {S : Type} {G : Graph S} {p q f r : S → Bool} {fs : List (Face S)}
variable {v w : S → S → Bool} {i j k a b : S} {s : List S}

def Symmetric (G : Graph S) (v : S → S → Bool) :=
  ∀ i j, G.edge i j → v i j = v j i

def EvenFaces (fs : List (Face S)) (v : S → S → Bool) :=
  ∀ i j k, CyclicFace fs i j k → (v i j ^^ v j k ^^ v k i) = false

def val (b : Bool) : Int := if b then 1 else 0

theorem even3 {x y z : Bool} (t : (x ^^ y ^^ z) = false) :
    (2:Int) ∣ val x + val y + val z := by
  cases x <;> cases y <;> cases z <;> first | decide | contradiction

theorem integrate (g : Gauge.exact_table G fs) (l : Symmetric G v) (t : EvenFaces fs v) :
    ∃ p, Split G v p := by
  obtain ⟨u,h⟩ := g 2 (fun i j => val (v i j)) (by
    intro i j e
    change (2:Int) ∣ val (v i j)+val (v j i)
    rw [l i j e]
    exact ⟨_,(Int.two_mul _).symm⟩) (fun _ _ _ m => even3 (t _ _ _ m))
  refine ⟨fun i => Compass.low (u i),?_⟩
  intro a b e
  have m : (2:Int) ∣ val (v a b) - (u b - u a) := h _ _ e
  simp only [Compass.low]
  cases q : v a b <;> rw [q] at m <;> simp [val] at m <;>
    simp only [zero,one,ne_eq,decide_eq_decide] <;> omega

def One (x y z : Bool) :=
  (x=false ∧ y=true ∧ z=true) ∨ (x=true ∧ y=false ∧ z=true) ∨ (x=true ∧ y=true ∧ z=false)

def Centered (fs : List (Face S)) (v : S → S → Bool) :=
  ∀ a b c, CyclicFace fs a b c → One (v a b) (v b c) (v c a)

theorem parity (m : Centered fs v) : EvenFaces fs v := by
  intro x y z h
  rcases m _ _ _ h with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;> rw [a,b,c] <;> rfl

theorem symmetric_of_split (t : Split G v p) : Symmetric G v :=
  fun a b h => by rw [← t a b h,← t b a (G.symm h),Bool.xor_comm]

theorem faces3 (a b c x y z : Bool) (p : a=b → x≠y) (q : b=c → y≠z) (r : c=a → z≠x) :
    One (a ^^ b) (b ^^ c) (c ^^ a) := by
  have d : ¬(a=b ∧ b=c) := by
    rintro ⟨rfl,rfl⟩
    cases x <;> cases y <;> cases z <;> simp_all
  cases a <;> cases b <;> cases c <;> simp_all [One]

theorem required (h : Fits G v p q) (r : Eliminate.validFaces G fs) : Centered fs v := by
  intro x y z t
  obtain ⟨a,b,c⟩ := Gauge.tri_edges r t
  rw [← h.1 _ _ a,← h.1 _ _ b,← h.1 _ _ c]
  exact faces3 _ _ _ (q x) (q y) (q z)
    (fun e => h.2 _ _ ⟨a,(alike h.1 a).mpr e⟩)
    (fun e => h.2 _ _ ⟨b,(alike h.1 b).mpr e⟩)
    (fun e => h.2 _ _ ⟨c,(alike h.1 c).mpr e⟩)

end Xinghan.Marked.Meeting
