import FourteenGapFanPair

/-! 在五邻轮上，三个非中心值的空位次数必为三、一、一，先不固定哪一种出现三次。 -/

namespace Xinghan.Joint.GapFan

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Xinghan.Joint.Chambers (tri spread net)
variable {L M : Type} {R S : V → V → Prop} {g : V → Color}
open Xinghan.Joint.Wiring
variable {p q : Slot V → L} {i₁ i₂ i₃ i₄ : Slot V}
open Xinghan.Joint.Reading (faithful)
variable {α β : L} {l' : List V}

theorem mass [DecidableEq L] {α β γ : L} {r : List L}
    (i : α ≠ β) (j : β ≠ γ) (k : γ ≠ α)
    (t : ∀ a ∈ r, a = α ∨ a = β ∨ a = γ) :
    r.count α + r.count β + r.count γ = r.length := by
  induction r with
  | nil => simp
  | cons a r ih =>
    have u := t a (List.mem_cons_self)
    have h := ih (fun _ l => t _ (List.mem_cons.mpr (.inr l)))
    simp only [counts,List.length_cons,hit]
    grind only

theorem in_page (m : net G) (h : faithful G R p)
    (t : tri G u v w) (d : run G x a b l) (i : α ∈ word p x a l) :
    α ∈ page p u v w := by
  obtain ⟨i₁,j,k,rfl⟩ := appears i d
  exact on_page m h.1 t (show present G (gap x i₁ j) from ⟨_,_,_,k,.inr (.inr (.inr rfl))⟩)

theorem length (p : Slot V → L) (x a : V) (l : List V) :
    (word p x a l).length = l.length := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp [word,ih]

def profile (a b c : Nat) :=
  a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ a + b + c = 5

theorem triple {a b c : Nat} (u : profile a b c) :
    (a = 3 ∧ b = 1 ∧ c = 1) ∨ (b = 3 ∧ c = 1 ∧ a = 1) ∨ (c = 3 ∧ a = 1 ∧ b = 1) := by
  unfold profile at u
  omega

theorem five [DecidableEq L] (m : net G) (h : faithful G R p)
    (t : tri G x y z) (d : run G x a a l) (o : l.length = 5) :
    let r := word p x a l
    profile (r.count (p (vertex y))) (r.count (p (vertex z))) (r.count (p (gap x y z))) := by
  have u := h.2 _ _ _ t
  simp [page] at u
  have k : l.length % 2 = 1 := by omega
  have j (i : L) := odd m h t d k (α:=i)
  refine ⟨(j _ (by simp [page])).mpr u.1.1,(j _ (by simp [page])).mpr u.1.2.1,
    (j _ (by simp [page])).mpr u.1.2.2,?_⟩
  rw [← o,← length p x a l]
  apply mass u.2.1.1 u.2.2 (Ne.symm u.2.1.2)
  intro i e
  have w := in_page m h t d e
  have b := (required m h t d k w).mp e
  simp [page,b.symm] at w
  exact w

end Xinghan.Joint.GapFan
