import Splitting

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {D : Type} {f : D → D} {G : Hypermap D}


/-- Signed holonomy of one facial orbit, in the positive direction. -/
def charge (f : D → D) (z : D → Digit) (x : D) := total f z x (order f x)

lemma total_shift (f : D → D) (z : D → Digit) (x : D) (k : ℕ) :
    z (f x) + total f z (f x) k = total f z x k + z (f (f^[k] x)) := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total,total,← add_assoc,ih,← iterate_succ_apply f (k+1),
      iterate_succ_apply' f (k+1),iterate_succ_apply' f k]

variable [Fintype D]

theorem charge_step (hf : Injective f) (z : D → Digit) (x : D) :
    charge f z (f x) = charge f z x := by
  have h1 := fconnect1 f x
  have he : order f (f x) = order f x := by
    apply order_congr
    exact fun y => ⟨connect_trans h1,connect_trans ((fconnect_sym hf) _ _ h1)⟩
  have ha := total_shift f z x (order f x)
  rw [iter_order hf,add_comm (z (f x))] at ha
  unfold charge
  rw [he]
  exact add_right_cancel ha

theorem charge_eq (hf : Injective f) (z : D → Digit) {x y : D}
    (h : fconnect f x y) : charge f z y = charge f z x := by
  induction h with
  | refl => rfl
  | tail _ e ih =>
    rw [← e,charge_step hf,ih]

lemma no_branch (hf : Injective f) (z : D → Digit) (x : D)
    (hx : charge f z x = 0) (a b : Digit) (p : fconnect (stepMap f (retreat f z)) (x,a) (x,b)) :
    a = b := by
  obtain ⟨m,hm⟩ := fconnect_iff_iterate.mp p
  have hb : IsPeriodicPt f m x := by
    rw [walk_value] at hm
    exact congrArg Prod.fst hm
  let F := stepMap f (retreat f z)
  have h1 : IsPeriodicPt F (order f x) (x,a) := by
    change F^[order f x] (x,a) = (x,a)
    unfold F
    rw [walk_value,iter_order hf,show total f z x (order f x) = 0 from hx,sub_zero]
  have hdiv : order f x ∣ m := by
    rw [order_eq_minimalPeriod hf]
    exact hb.minimalPeriod_dvd
  have he : F^[m] (x,a) = (x,a) :=
    isPeriodicPt_iff_minimalPeriod_dvd.mpr (dvd_trans h1.minimalPeriod_dvd hdiv)
  exact congrArg Prod.snd (he.symm.trans hm)

lemma three_reached : ∀ a b s : Digit, s ≠ 0 → a = b ∨ a-s = b ∨ a-s-s = b := by decide

theorem full_branch (hf : Injective f) (z : D → Digit) (x : D)
    (hx : charge f z x ≠ 0) (a b : Digit) :
    fconnect (stepMap f (retreat f z)) (x,a) (x,b) := by
  have lap (t : Digit) : fconnect (stepMap f (retreat f z)) (x,t) (x,t-charge f z x) := by
    have h := fconnect_iterate (stepMap f (retreat f z)) (x,t) (order f x)
    rw [walk_value,iter_order hf] at h
    exact h
  rcases three_reached a b _ hx with h|h|h
  · rw [← h]
  · rw [← h]
    exact lap a
  · rw [← h]
    exact connect_trans (lap a) (lap _)

def defect (f : D → D) (z : D → Digit) (q : Parts (frel f)) : Prop :=
  charge f z (surjInv (block_surj _) q) ≠ 0

def defects (f : D → D) (z : D → Digit) : ℕ :=
  Fintype.card {q // defect f z q}

theorem defect_at (hf : Injective f) (z : D → Digit) (x : D) :
    defect f z (block (frel f) x) ↔ charge f z x ≠ 0 := by
  let j := surjInv (block_surj (frel f))
  have h : fconnect f (j (block (frel f) x)) x :=
    (block_eq (fconnect_sym hf) _ _).mp (surjInv_eq (block_surj _) _)
  unfold defect
  rw [charge_eq hf z h]

theorem branch_count (hf : Injective f) (z : D → Digit) (hi : Injective (stepMap f (retreat f z))) :
    fcard (stepMap f (retreat f z)) Set.univ + 2 * defects f z = 3 * fcard f Set.univ := by
  have h := count_split (fconnect_sym hf) (fconnect_sym hi)
    (by rintro x _ rfl a;exact ⟨retreat f z x a,rfl⟩)
    (fun _ _ _ _ h => project_path h)
    (surjInv (block_surj (frel f))) (surjInv_eq (block_surj _))
    (defect f z) (fun q e => full_branch hf z _ e)
    (fun q e => no_branch hf z _ (not_ne_iff.mp e))
  have ht := Fintype.card_congr (Equiv.sumCompl (defect f z))
  rw [Fintype.card_sum,count_parts] at ht
  rw [show Fintype.card Digit = 3 by exact Fintype.card_fin 3] at h
  unfold defects fcard
  omega

end Xinghan.Plane
