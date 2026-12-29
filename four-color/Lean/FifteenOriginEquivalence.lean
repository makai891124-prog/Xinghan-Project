import FifteenOriginTarget

/-!
任意无自环无向图的至多四色顶点标记，等价于一张整数坐标表同时满足所有闭路的面积奇偶要求。坐标可以重合，边不要求直线嵌入。这一步没有证明每张平面图都有合适的坐标。
-/
namespace Xinghan.Marked.Moving

open Exchange Compass DASMobius

variable {S : Type} {A : S → S → Prop} {i j : S}
variable {n : Nat} {w v : S → S → Bool} {b : Bool} {p : Fin n → S}

def horizontal (c : S → Q) (i : S) : Int := (Compass.encode (bits (c i)).1).toNat
def vertical (c : S → Q) (i : S) : Int := (Compass.encode (bits (c i)).2).toNat

theorem labels_back (c : S → Q) : parityLabel (horizontal c) (vertical c) = c := by
  funext i
  simp only [parityLabel,horizontal,vertical,Compass.extract,recover]

theorem four_iff_area (g : Loopless A) (u : BothWays A) :
    Four A ↔ ∃ x y : S → Int, ParityArea A x y := by
  classical
  rw [four_iff_sign g u]
  constructor
  · rintro ⟨c,m⟩
    exact ⟨horizontal c,vertical c,(convert g _ _).mp (by rw [labels_back]; exact m)⟩
  rintro ⟨x,y,m⟩
  exact ⟨_,(convert g x y).mpr m⟩

theorem fixed_area (g : Loopless A) (u : BothWays A) (x y : S → Int) :
    ParityArea A x y ↔
    ∃ f : S → Bool, ∀ i j, A i j → ((f i ^^ f j) = true ↔ parityLabel x y i = parityLabel x y j) := by
  classical
  rw [← convert g,orientation u (defects_alt _)]
  apply exists_congr
  intro f
  constructor
  · intro h a b e; rw [h a b e,bad_edge (g a b e)]
  intro h a b e
  exact Bool.eq_iff_iff.mpr ((h a b e).trans (bad_edge (g a b e)).symm)

theorem repair_area (g : Loopless A) (u : BothWays A)
    (x y : S → Int) (m : ParityArea A x y) :
    ∃ f, Paint A (swapHalf (parityLabel x y) f) := by
  classical
  obtain ⟨f,t⟩ := (orientation u (defects_alt _)).mp ((convert g x y).mpr m)
  exact ⟨f,repair g t⟩

end Xinghan.Marked.Moving
