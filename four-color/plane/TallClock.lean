import Integral

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D : Type} {G : Hypermap D}


variable [Fintype D] {n : ℤ} {k : D → ℤ}

/-- Move a clock off its circle. For every specified dial reading, all its
    digits modulo the circumference survive on the entire surface. -/
theorem lift_clock (hp : G.Planar) (h : G.PlainCubic)
    (big : 10 ≤ n) (hc : ClockFace G n k) :
    ∃ a : D → ℤ, (∀ x, a (G.face x) = a x) ∧
      (∀ x, smallArc (a (G.edge x) - a x)) ∧ (∀ x, n ∣ k x - a x) := by
  obtain ⟨d,hd,link⟩ := unwrap_clock h big hc
  obtain ⟨z,hz⟩ := integral_potential hp h hd.flip hd.close
  let p := fun x => k x - z x
  have stable (x y : D) (l : G.glink x y) : n ∣ p y - p x := by
    have cross (t : D) : n ∣ p (G.edge t) - p t := by
      unfold p
      rw [hz.edge,show k (G.edge t) - (z t + d t) - (k t - z t) =
          k (G.edge t) - k t - d t by omega]
      exact link t
    have along (t : D) : p (G.face t) = p t := by unfold p;rw [hc.same,hz.face]
    rcases l with rfl|rfl|rfl
    · exact cross x
    · have e := Int.dvd_neg.mpr (cross (G.node x))
      rw [neg_sub,←along (G.edge (G.node x)),G.nodeK] at e
      exact e
    · rw [along,sub_self]
      exact dvd_zero _
  have invariant {x y : D} (path : G.gcomp x y) : n ∣ p y - p x := by
    induction path with
    | refl => rw [sub_self];exact dvd_zero _
    | @tail u v _ link ih =>
      have e := Int.dvd_add (stable u v link) ih
      rwa [sub_add_sub_cancel] at e
  let root := surjInv (block_surj G.glink)
  let r := fun x => root (block G.glink x)
  refine ⟨fun x => z x + p (r x),?_,?_,?_⟩
  · intro x
    dsimp only [r]
    rw [hz.face,←(block_eq G.glinkC _ _).mpr (connect_of_rel (G.glinkF x))]
  · intro x
    dsimp only [r]
    rw [hz.edge,←(block_eq G.glinkC _ _).mpr (connect_of_rel (G.glinkE x)),
      add_sub_add_right_eq_sub,add_sub_cancel_left]
    exact hd.short x
  · intro x
    rw [← sub_sub]
    exact invariant ((block_eq G.glinkC (r x) x).mp (surjInv_eq (block_surj G.glink) _))

def UnitLift (G : Hypermap D) (u : D → Fifth) (f : D → ℤ) : Prop :=
  (∀ x, f (G.face x) = f x) ∧
  (∀ x, u x = 1 → f (G.edge x) = f x + 1) ∧
  (∀ x, u x = -1 → f (G.edge x) = f x - 1)

/-- Even if only the short edges are constrained, every consistent bit
    lifts to integer levels with unit steps on them. -/
theorem exact_short {c : D → Fifth} {s : D → Bool} (hp : G.Planar)
    (h : G.PlainCubic) (hc : Five G c) (hb : SplitShort G (diff5 G c) s) :
    ∃ a : D → ℤ, UnitLift G (diff5 G c) a ∧ (∀ x, smallArc (a (G.edge x)-a x)) ∧
      (∀ x, residue (a x) = c x) ∧ (∀ x, parityBit (a x) = s x) := by
  obtain ⟨a,hs,hl,hd⟩ := lift_clock hp h (by decide) (ten_join hc hb)
  have he (x : D) : (tick (c x) (s x) - a x) % 10 = 0 :=
    Int.emod_eq_zero_of_dvd (hd x)
  have hr (x : D) : residue (a x) = c x := by
    conv => rhs; rw [←tick_residue (c x) (s x)]
    apply Fin.ext
    have t := he x
    simp only [residue]
    omega
  have hp' (x : D) : parityBit (a x) = s x := by
    conv => rhs; rw [←tick_bit (c x) (s x)]
    have t := he x
    simp only [parityBit,decide_eq_decide]
    omega
  refine ⟨a,⟨hs,?_,?_⟩,hl,hr,hp'⟩
  · intro x h1
    rw [diff5,← hr,← hr,sub_eq_iff_eq_add] at h1
    have t := congrArg Fin.val h1
    have v := hl x
    simp only [Fin.val_add,residue,Fin.val_one] at t
    unfold smallArc at v
    omega
  · intro x h1
    replace h1 := congrArg Neg.neg h1
    rw [diff5,neg_sub,neg_neg,← hr,← hr,sub_eq_iff_eq_add] at h1
    have t := congrArg Fin.val h1
    have v := hl x
    simp only [Fin.val_add,residue,Fin.val_one] at t
    unfold smallArc at v
    omega

end Xinghan.Plane
