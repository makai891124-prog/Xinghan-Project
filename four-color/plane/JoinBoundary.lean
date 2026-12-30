import Target

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Pairing

variable {D : Type} {G : Hypermap D}
variable {M H z s : D → Bool} {a : D → Color}


def countOpen (f : D → D) (H : D → Bool) (x : D) : ℕ → ℕ
  | 0 => 0
  | k+1 => countOpen f H x k + if H (f^[k] x) then 0 else 1

def onArc (H : D → Bool) (x : D) (b : Bool) := b ^^ (! H x)

lemma run_count (f : D → D) (H : D → Bool) (x : D) (a : Bool) (k : ℕ) :
    (stepMap f (onArc H))^[k] (x,a) =
      (f^[k] x, if countOpen f H x k % 2 = 0 then a else !a) := by
  induction k with
  | zero => simp [countOpen]
  | succ k ih =>
    rw [iterate_succ_apply',ih,iterate_succ_apply',countOpen]
    simp only [stepMap,onArc,Prod.mk.injEq,true_and]
    cases e : H (f^[k] x) <;> simp only [Bool.false_eq_true,↓reduceIte]
    · split <;> split <;> simp_all only [Bool.not_false,Bool.xor_true,Bool.not_not] <;> omega
    · simp

lemma lap_iff [Finite D] {f : D → D} (hf : Injective f) (H : D → Bool) :
    Returns f (onArc H) ↔ ∀ x, countOpen f H x (order f x) % 2 = 0 := by
  constructor
  · intro h x
    have hp := fconnect_iterate (stepMap f (onArc H)) (x,false) (order f x)
    rw [run_count,iter_order hf] at hp
    have hx := h x _ _ hp
    split at hx
    · assumption
    · contradiction
  · intro h x a b p
    obtain ⟨m,hm⟩ := fconnect_iff_iterate.mp p
    have hb : IsPeriodicPt f m x := by
      rw [run_count] at hm
      exact congrArg Prod.fst hm
    let F := stepMap f (onArc H)
    have h1 : IsPeriodicPt F (order f x) (x,a) := by
      change F^[order f x] (x,a) = (x,a)
      unfold F
      rw [run_count,iter_order hf,ite_eq_left (h x)]
    have hdiv : order f x ∣ m := by
      rw [order_eq_minimalPeriod hf]
      exact hb.minimalPeriod_dvd
    have he : F^[m] (x,a) = (x,a) :=
      isPeriodicPt_iff_minimalPeriod_dvd.mpr (dvd_trans h1.minimalPeriod_dvd hdiv)
    exact congrArg Prod.snd (he.symm.trans hm)

end Pairing

end Xinghan.Plane
