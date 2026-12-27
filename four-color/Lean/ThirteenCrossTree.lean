import ThirteenCrossFlat

/-! 每个反对称边权都为势差时，缩去任意一边恰损失一条。由此证明森林边数界。 -/

namespace Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

noncomputable def pulse (a b i j : V) : Int :=
  (if i = a ∧ j = b then 1 else 0) - (if i = b ∧ j = a then 1 else 0)

theorem pulse_skew (a b : V) : skew (pulse a b) := by
  intro i j
  simp only [pulse,and_comm (a := j = a) (b := i = b),
    and_comm (a := j = b) (b := i = a)]
  omega

theorem acyclic.no_corner (tree : acyclic G) (xy : G.edge x y)
    (xz : G.edge x z) (yz : G.edge y z) : False := by
  have ne (i j) (e : G.edge i j) : i ≠ j := by rintro rfl; exact G.irr _ e
  obtain ⟨f,h⟩ := tree _ (pulse_skew x y)
  have a := h x y xy
  have b := h x z xz
  have c := h y z yz
  simp [pulse,ne _ _ xy,(ne _ _ yz).symm,(ne _ _ xz).symm] at a b c
  omega

theorem acyclic.edge_bound (tree : acyclic G) (sup : Supports G s)
    (pos : 1 ≤ s.length) :
    degreeSum G.edge s + 2 ≤ 2 * s.length := by
  suffices aux : ∀ n, s.length = n → degreeSum G.edge s + 2 ≤ 2 * n from aux _ rfl
  intro n
  induction n using Nat.strongRecOn generalizing G s with
  | ind n ih =>
    intro eq
    by_cases e : ∃ x y, G.edge x y
    · obtain ⟨x,y,xy⟩ := e
      have ym : y ∈ s.erase x := (List.mem_erase_of_ne
        (show y ≠ x by rintro rfl; exact G.irr _ xy)).mpr (sup.2 _ _ xy).2
      have size := List.length_erase_of_mem (sup.2 _ _ xy).1
      have no : overlap G x y ((s.erase x).erase y) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro z hz
        obtain ⟨_,a,b⟩ := Euler.mem_neighbors.mp hz
        exact tree.no_corner xy a b
      have h := ih _ (show (s.erase x).length < n by omega)
        (tree.shrink xy) (contracted_support sup xy) (List.length_pos_of_mem ym) rfl
      have t := contraction_count sup xy
      rw [no,List.length_nil] at t
      omega
    rw [degreeSum_zero _ e]
    omega

theorem triangular.forest (fill : triangular G)
    (bip : ∀ a b, G.edge a b → h a ≠ h b) : acyclic G := by
  intro W sk
  apply fill W sk
  intro x y z xy yz zx
  exact (bip _ _ zx ((Bool.eq_not_of_ne (bip _ _ yz).symm).trans
    (Bool.eq_not_of_ne (bip _ _ xy)).symm)).elim

end Xinghan.Joint.Crossing
