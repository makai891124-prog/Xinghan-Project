import FifteenOriginCriterion
import FourteenSignFieldResult

/-!
接回已有的图、有限支撑与平面性定义。将面积要求直接接到五邻点双重复用和三角面赋号的相邻两零目标。三个普遍命题仍未在这里证明。
-/
namespace Xinghan.Marked.Moving

open Xinghan.Reduction Xinghan.Joint
variable {S : Type} {A : S → S → Prop} {G : Graph S}

theorem to_old {c : S → Q} (a : Paint A c) : Boundary.Proper A (fun i => bits (c i)) :=
  fun i j m e => a i j m (bits_inj e)

theorem from_old {c : S → Boundary.Color} (a : Boundary.Proper A c) :
    Paint A (fun i => decode (c i).1 (c i).2) := by
  intro i j m e
  apply a i j m
  simpa only [bits_read] using congrArg bits e

theorem colors : Boundary.Colorable A ↔ Four A :=
  ⟨fun ⟨_,t⟩ => ⟨_,from_old t⟩, fun ⟨_,t⟩ => ⟨_,to_old t⟩⟩

theorem irreflexive (G : Graph S) : Loopless G.edge := by
  rintro i j e rfl
  exact G.irr _ e

theorem reversible (G : Graph S) : Compass.BothWays G.edge := fun _ _ e => G.symm e

theorem for_graph (G : Graph S) :
    Boundary.Colorable G.edge ↔ ∃ x y : S → Int, ParityArea G.edge x y :=
  colors.trans (four_iff_area (irreflexive G) (reversible G))

def area_goal := ∀ (S : Type) (G : Graph S) (s : List S),
  Planar G → Supports G s → ∃ x y : S → Int, ParityArea G.edge x y

theorem bridge : FourColor ↔ area_goal :=
  ⟨fun t S G s m h => (for_graph G).mp (t S G s m h),
   fun t S G s m h => (for_graph G).mpr (t S G s m h)⟩

theorem sign_bridge : area_goal ↔ SignField.two_zeros :=
  bridge.symm.trans SignField.four_iff_sign

theorem wheel {v : S} {t : List S} (ht : Rim G v t) (len : t.length = 5) :
    DoubleUse G v ↔ ∃ x y : S → Int, ParityArea G.edge x y :=
  (double_iff ht len).trans (for_graph G)

end Xinghan.Marked.Moving
