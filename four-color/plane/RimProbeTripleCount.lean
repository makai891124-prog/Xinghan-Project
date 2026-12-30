import RimProbeTripleFourth

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

variable {j : Fin 5} {c d : Bool}


variable {U W J : Finset V}

variable {l r₀ : Hue}

variable {γ δ η : Fin 5 → Bool}

variable {M : (Fin 5 → Bool) → ℤ}

lemma richWord.one (h : richWord M) (u : 0 < twinMass M i j c d)
    (v : twinMass M i j c d < 16) :
    ∃ β, β i = c ∧ β j = d ∧ M β = twinMass M i j c d := by
  let F := cellPiece M i j c d
  change 0 < ∑ β, F β at u
  obtain ⟨β,y⟩ : ∃ β, 0 < F β := by
    by_contra! n
    exact (not_lt_of_ge (Finset.sum_nonpos (fun β _ => n β))) u
  unfold F cellPiece at y
  split at y <;> [skip;omega]
  rename_i t
  refine ⟨β,t.1,t.2,?_⟩
  change M β = ∑ γ, F γ
  rw [Finset.sum_eq_single β]
  · exact (ite_eq_left t).symm
  · intro γ _ r
    unfold F cellPiece
    split
    · rename_i w
      have p := h γ
      by_contra s
      have b := h.share y (show 0 < M γ by omega) (Ne.symm r)
        (w.1.trans t.1.symm) (w.2.trans t.2.symm)
      rw [t.1,t.2] at b
      exact (not_lt_of_ge b) v
    rfl
  simp
variable [Fintype V]

theorem FullFan.small_mass
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (t : (holes R x).card < 5760)
    (m : threeSixes R S p)
    (a : 0 < viewMass (holes R x) p (afterJoint q) β) :
    viewMass (holes R x) p (afterJoint q) β = 8 := by
  obtain ⟨j,_,_,r⟩ := m 0 1
  have e := h.cell_balance z k t (i:=j-1) (by rwa [sub_add_cancel]) (β (j-1)) (β j)
  dsimp only at e
  rw [sub_add_cancel] at e
  have u := h.at_least_twice z k
  obtain ⟨γ,l,w,y⟩ := richWord.one u (by exact lt_of_lt_of_le (by decide) e.1) e.2
  have p := h.two_signs z k t r a (show 0 < viewMass _ _ _ γ by omega) l w
  subst γ
  have d := h.orbit_dvd z.toCriticalNet k β
  have n := h.no_three_rows z k (h.under_sixty z k t m a)
  omega

theorem FullFan.small_cell
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (t : (holes R x).card < 5760)
    (m : threeSixes R S p) (e : (friends R S (p (i+1))).card = 6) (c d : Bool) :
    twinMass (viewMass (holes R x) p (afterJoint q)) i (i+1) c d = 8 := by
  have w := h.cell_balance z k t e c d
  obtain ⟨β,_,_,l⟩ := richWord.one (h.at_least_twice z k)
    (lt_of_lt_of_le (by decide) w.1) w.2
  rw [← l]
  exact h.small_mass z k t m (l.symm ▸ lt_of_lt_of_le (by decide) w.1)

theorem FullFan.forty_or_sixty
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (m : threeSixes R S p) : (holes R x).card = 3840 ∨ 5760 ≤ (holes R x).card := by
  by_cases t : (holes R x).card < 5760
  · obtain ⟨j,_,_,r⟩ := m 0 1
    have w := h.small_cell z k t m (i:=j-1) (by rwa [sub_add_cancel])
    have b := (h.joint_views z.toCriticalNet k).twin_balance (j-1) (j-1+1)
    have a := b false true
    have d := b false false
    rw [ite_eq_right (by decide : false ≠ true),w] at a
    rw [ite_eq_left rfl,w] at d
    have p := h.spot_total z.toCriticalNet
    omega
  exact .inr (le_of_not_gt t)
end Frontier

end Xinghan.Plane
