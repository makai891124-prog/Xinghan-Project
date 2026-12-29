import FifteenNeedleMiddle

/-!
两份合法记录在居中边上相同。在一面上，知道一条偏移边是否读数相等，就知道另一条偏移边上是否相等。沿实际面表传播。
-/
namespace Xinghan.Marked.Needle

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Ten (Face Edge)
open Meeting (Centered Symmetric Link Fits spin Side)

variable {S : Type} [DecidableEq S] {G : Graph S} {s : List S} {fs : List (Face S)}
  {v : S → S → Bool} {i j k a b : S} {x y : Edge S → P}

def matchEdge (G : Graph S) (s : List S) (x y : Edge S → P) (i j : S) :=
  G.edge i j ∧ x (key s i j) = y (key s i j)

theorem transmit (p : Supports G s) (r : Eliminate.validFaces G fs) (u : Symmetric G v)
    (m : Centered fs v) (h : Proper (dual s fs) x) (g : Proper (dual s fs) y)
    (t : ∀ e ∈ middle s fs v, x e = y e) (l : Link fs v i j a b) :
    matchEdge G s x y i j ↔ matchEdge G s x y a b := by
  induction l with
  | start => exact Iff.rfl
  | back =>
    constructor <;> rintro ⟨e,k⟩ <;> exact ⟨G.symm e,by rw [key_symm p (G.symm e),k]⟩
  | atFace f w z =>
    obtain ⟨a,b,_⟩ := Gauge.tri_edges r f
    have d := (middle_key r u s (spin (spin f))).mpr (Meeting.agree_face m f w z)
    simp only [matchEdge,and_iff_right a,and_iff_right b]
    exact force_pair (cyclic_proper h f) (cyclic_proper g f) (t _ d)
  | turn _ ind => exact ind.symm
  | add _ _ h k => exact h.trans k

theorem pin_all (p : Supports G s) (r : Eliminate.validFaces G fs) (u : Symmetric G v)
    (m : Centered fs v) (d : Side G v i j)
    (l : ∀ a b, Side G v a b → Link fs v i j a b) :
    Pins (dual s fs) (key s i j :: middle s fs v) := by
  intro x y h g z e t
  obtain ⟨a,b,c,f,rfl⟩ := used e t
  have w (e) (he : e ∈ middle s fs v) := z e (List.mem_cons_of_mem _ he)
  cases q : v a b with
  | false => exact w _ ((middle_key r u s f).mpr q)
  | true =>
    have path := l a b ⟨(Gauge.tri_edges r f).1,q⟩
    exact ((transmit p r u m h g w path).mp ⟨d.1,z _ List.mem_cons_self⟩).2

end Xinghan.Marked.Needle
