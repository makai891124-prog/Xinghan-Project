import FourteenOriginAtlasRead

/-! 同一乘积空间里相容分区与规范化着色逐份互逆。这是等价性，未预设交集非空。 -/

namespace Xinghan.Joint.OriginAtlas

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color)
variable {V : Type} {G : Graph V} {x y z u v w : V} {α β γ : Color}
open MovingOrigin (Point Place Chart origin shift rotate view frame quadrant
  report upper lower mate cw ccw across pair choose)
variable {p q o r b : Point} {d k : Int} {c : Chart} {j : Place}

open Xinghan.Boundary (Proper Colorable)
variable {f g : V → Color} {s l : List V}

def feasible (G : Graph V) : Prop := ∃ A : Space G, coherent A

def intersection (G : Graph V) : Prop :=
  ∃ A : Space G, aligned A ∧ ∀ x, ∃ a, cluster A x a

theorem iff_feasible (n : Supports G s) : Colorable G.edge ↔ feasible G := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨_,encode_ok h⟩
  rintro ⟨A,a⟩
  exact ⟨_,valid n a⟩

theorem iff_intersection (n : Supports G s) : Colorable G.edge ↔ intersection G := by
  rw [iff_feasible n]
  simp only [intersection,feasible,coherent,all_edges]

theorem inverse (n : Supports G s) :
    (∀ f, Proper G.edge f → normalized G f → decode (encode G f) s = f) ∧
      (∀ A : Space G, coherent A → encode G (decode A s) = A) :=
  ⟨fun _ h => decode_encode n h,fun _ h => encode_decode n h⟩

theorem four_iff : FourColor ↔
    ∀ (V : Type) (G : Graph V) (s : List V), Planar G → Supports G s → intersection G :=
  ⟨fun h V G s p n => (iff_intersection n).mp (h V G s p n),
    fun h V G s p n => (iff_intersection n).mpr (h V G s p n)⟩

theorem exit_iff : Completion.exit_problem ↔
    ∀ (V : Type) (G : Graph V) (s : List V), Planar G → Supports G s → intersection G :=
  Completion.four_iff_exit.symm.trans four_iff

end Xinghan.Joint.OriginAtlas
