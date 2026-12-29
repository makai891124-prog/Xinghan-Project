import TenGoal

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D : Type} {G : Hypermap D}


/-- Work on all finite cyclic dials at once, including the one-point dial. -/
def addDial (G : Hypermap D) (d : D → ℤ) (n : ℕ) : Moves G (Fin (n+1)) where
  e x t := t + (d x : Fin (n+1))
  n x t := t - (d (G.node x) : Fin (n+1))
  f _ t := t
  triangle x t := by rw [G.edgeK,add_sub_cancel_right]

lemma separated_cast (a b : ℤ) (h : ∀ n : ℕ, (a : Fin (n+1)) = (b : Fin (n+1))) :
    a = b := by
  let m := (a-b).natAbs
  have e : (↑(a-b) : Fin (m+1)) = 0 := by rw [Int.cast_sub,h m,sub_self]
  have hv := congrArg Fin.val e
  rw [Fin.val_intCast,Fin.val_zero] at hv
  have pos : 0 < (↑(m+1) : ℤ) := by omega
  have lo := Int.emod_nonneg (a-b) (ne_of_gt pos)
  have dv : (↑(m+1):ℤ) ∣ a-b := Int.dvd_of_emod_eq_zero (by omega)
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv (by unfold m;omega))

variable [Fintype D] {d : D → ℤ}

theorem flat_dial (h : G.PlainCubic)
    (he : ∀ x, d (G.edge x) = -d x)
    (hn : ∀ x, d x + d (G.node x) + d (G.node (G.node x)) = 0)
    (n : ℕ) : (addDial G d n).Flat := by
  constructor
  · refine return_two (fun x => G.plainP.mp h.plain x (Set.mem_univ x)) ?_
    intro x t
    change t + (d x : Fin (n+1)) + (d (G.edge x) : Fin (n+1)) = t
    rw [he,Int.cast_neg,add_neg_cancel_right]
  · refine return_three (fun x => G.cubicP.mp h.cubic x (Set.mem_univ x)) ?_
    intro x t
    change t - (d (G.node x) : Fin (n+1)) - (d (G.node (G.node x)) : Fin (n+1)) -
      (d (G.node (G.node (G.node x))) : Fin (n+1)) = t
    have e := hn (G.node x)
    rw [sub_sub,sub_sub,←add_assoc,←Int.cast_add,←Int.cast_add,e,Int.cast_zero,sub_zero]
  · exact stay _

structure Potential (G : Hypermap D) (d k : D → ℤ) : Prop where
  edge : ∀ x, k (G.edge x) = k x + d x
  face : ∀ x, k (G.face x) = k x

/-- Exact integration over the integers. There is no bound on the increments,
    nor on the number of times a walk visits any part of the surface. -/
theorem integral_potential (hp : G.Planar) (h : G.PlainCubic)
    (he : ∀ x, d (G.edge x) = -d x)
    (hn : ∀ x, d x + d (G.node x) + d (G.node (G.node x)) = 0) :
    ∃ k, Potential G d k := by
  choose z hz using fun n => (addDial G d n).integrate hp (flat_dial h he hn n)
  have common {x y : D} (p : G.gcomp x y) :
      ∃ a : ℤ, ∀ n, z n y = z n x + a := by
    induction p with
    | refl => exact ⟨0,fun _ => by rw [Int.cast_zero,add_zero]⟩
    | @tail u v _ link ih =>
      obtain ⟨a,ha⟩ := ih
      rcases link with rfl|rfl|rfl
      · refine ⟨a+d u,fun n => ?_⟩
        have step : z n (G.edge u) = z n u + d u := (hz n).edge u
        rw [step,ha,Int.cast_add,add_assoc]
      · refine ⟨a-d (G.node u),fun n => ?_⟩
        have step : z n (G.node u) = z n u - d (G.node u) := (hz n).node u
        rw [step,ha,Int.cast_sub,add_sub_assoc]
      · exact ⟨a,fun n => ((hz n).face u).trans (ha n)⟩
  let root := surjInv (block_surj G.glink)
  have start (x : D) : G.gcomp (root (block G.glink x)) x :=
    (block_eq G.glinkC _ _).mp (surjInv_eq (block_surj G.glink) _)
  choose k hk using fun x => common (start x)
  refine ⟨k,fun x => separated_cast _ _ (fun n => ?_),fun x => separated_cast _ _ (fun n => ?_)⟩
  · have ee := hk (G.edge x) n
    have step : z n (G.edge x) = z n x + d x := (hz n).edge x
    rw [step,hk x n,←(block_eq G.glinkC _ _).mpr (connect_of_rel (G.glinkE x)),add_assoc] at ee
    rw [Int.cast_add]
    exact add_left_cancel ee.symm
  · have ef := hk (G.face x) n
    have step : z n (G.face x) = z n x := (hz n).face x
    rw [step,hk x n,←(block_eq G.glinkC _ _).mpr (connect_of_rel (G.glinkF x))] at ef
    exact add_left_cancel ef.symm

end Xinghan.Plane
