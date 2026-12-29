import FifteenOriginCross

/-!
在足够大的偶数倍数上，任意四标签表都可由每轴只取 0、1 的挪动写入。严格转向不会改变。一张无三点共线的整数直线图可以保住原来的无交叉判断。
-/
namespace Xinghan.Marked.Moving

open Compass

variable {S : Type} {x y : S → Int} {m r : Int} {i j k : S} {A : S → S → Prop}

def Drawing (A : S → S → Prop) (x y : S → Int) :=
  DistinctPoints x y ∧ Regular x y ∧ Noncrossing A x y

def Preserved (r : Int) (x y X Y : S → Int) :=
  close r x X ∧ close r y Y ∧ order x y X Y ∧ (DistinctPoints x y → DistinctPoints X Y)

theorem survives {X Y : S → Int} (h : Preserved r x y X Y) (d : Drawing A x y) :
    Drawing A X Y := ⟨h.2.2.2 d.1,regular_moves d.2.1 h.2.2.1,noncross d.2.1 h.2.2.1 d.2.2⟩

theorem single (b : Bool) :
    (0 : Int) ≤ (Compass.encode b).toNat ∧ ((Compass.encode b).toNat : Int) ≤ 1 := by
  cases b <;> decide

theorem label_lift (x y : S → Int) (c : S → Q) (e : low r = false) :
    parityLabel (grow r x (horizontal c)) (grow r y (vertical c)) = c := by
  funext i
  simp only [parityLabel,grow,low_add,low_mul,e,Bool.false_and,Bool.false_xor]
  simp only [horizontal,vertical,Compass.extract,recover]

theorem any_label (m0 : 0≤m) (s : 4*m+3≤r) (e : low r = false)
    (hx : span m x) (hy : span m y) (c : S → Q) :
    ∃ X Y, Preserved r x y X Y ∧ parityLabel X Y = c := by
  have hu : ones (horizontal c) := fun _ => single _
  have hv : ones (vertical c) := fun _ => single _
  exact ⟨_,_,⟨near r x hu,near r y hv,growing s hx hy hu hv,distinct (by omega) hu hv⟩,label_lift x y c e⟩

theorem shaped (m0 : 0≤m) (s : 4*m+3≤r) (e : low r = false)
    (hx : span m x) (hy : span m y) (d : Drawing A x y) (g : Loopless A) (u : BothWays A) :
    Four A ↔ ∃ X Y, Preserved r x y X Y ∧ Drawing A X Y ∧ ParityArea A X Y := by
  classical
  constructor
  · rintro ⟨c,t⟩
    obtain ⟨X,Y,h,z⟩ := any_label m0 s e hx hy c
    exact ⟨X,Y,h,survives h d,(convert g X Y).mp (by rw [z]; exact solved (fixed_control g t))⟩
  rintro ⟨X,Y,_,_,z⟩
  exact (four_iff_area g u).mpr ⟨X,Y,z⟩

end Xinghan.Marked.Moving
