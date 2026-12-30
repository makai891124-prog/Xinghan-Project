import MixBits

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D I : Type} {G : Hypermap D} [Fintype D]
variable {x y : D} {U W Z : Set (Site G)} {u v w : D → ℚ} {h : G.PlainCubic}
variable {a b c d e : I} {p : I → D}

open Pairing


open Fin.CommRing
variable {f g l r : D → Bit}


omit [Fintype D] in
lemma constantFace.product (k : constantFace G f) (l : constantFace G g) :
    constantFace G (fun x => f x * g x) := by
  intro x
  simp only [k x,l x]

lemma signal_reverse (hp : G.Plain) (f : D → Bit) (x : D) :
    signal G f (G.edge x) = signal G f x := by
  rw [signal,signal,G.plain_eq hp,add_comm]

lemma constantFace.all (k : constantFace G f) (U : Set (Site G)) :
    (∑ x, if site G x ∈ U then signal G f x else 0) = 0 := by
  have e : (∑ x, if site G x ∈ U then f x else 0) =
      ∑ x, if site G x ∈ U then f (G.edge x) else 0 := by
    apply Fintype.sum_bijective G.node
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨G.nodeI,rfl⟩)
    intro x
    have c := k (G.edge (G.node x))
    rw [G.nodeK] at c
    simp only [same_site,c]
  have j (x : D) : (if site G x ∈ U then signal G f x else 0) =
      (if site G x ∈ U then f x else 0) + (if site G x ∈ U then f (G.edge x) else 0) := by
    split <;> simp [signal]
  rw [Finset.sum_congr rfl (fun x _ => j x),Finset.sum_add_distrib,e,double]

lemma constantFace.flux (hp : G.Plain) (k : constantFace G f) (U : Set (Site G)) :
    (∑ x, if exiting G U x then signal G f x else 0) = 0 := by
  let F (x : D) := if site G x ∈ U ∧ site G (G.edge x) ∈ U then signal G f x else 0
  have c : ∑ x, F x = 0 := cancels hp (r:=F) (by
    intro x
    unfold F
    simp only [G.plain_eq hp,signal_reverse hp,and_comm])
  have q (x : D) : (if site G x ∈ U then signal G f x else 0) =
      F x + (if exiting G U x then signal G f x else 0) := by
    have a : exiting G U x ↔ site G x ∈ U ∧ site G (G.edge x) ∉ U := Iff.rfl
    by_cases b : site G x ∈ U <;> by_cases d : site G (G.edge x) ∈ U <;> simp [a,b,d,F]
  have u := k.all U
  rw [Finset.sum_congr rfl (fun x _ => q x),Finset.sum_add_distrib,c,zero_add] at u
  exact u

end Marginal

end Xinghan.Plane
