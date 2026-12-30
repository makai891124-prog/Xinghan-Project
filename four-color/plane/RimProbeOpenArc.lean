import RimProbeEighteen

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

variable {U W : Finset V} {t : V}

lemma same_side (hr : Neighbours R) (q : fence R U K) (v0 : v ∉ K) (w0 : w ∉ K)
    (e : R v w) : v ∈ U ↔ w ∈ U := by
  exact ⟨fun m => by_contra fun n => w0 (q _ m _ n e),
    fun m => by_contra fun n => v0 (q _ m _ n (hr.back _ _ e))⟩

lemma ApexRim.along (h : ApexRim R x u) (hr : Neighbours R) (q : fence R U K)
    (le : i ≤ j) (free : ∀ l, i ≤ l → l ≤ j → u l ∉ K) : u i ∈ U ↔ u j ∈ U := by
  induction e : j.val generalizing j with
  | zero => rw [show i = j by omega]
  | succ k ih =>
    by_cases p : i = j
    · rw [p]
    let t : Fin n := ⟨k,by omega⟩
    have tk : t.val = k := rfl
    have v : i ≤ t := by omega
    have r := ih v (fun l s m => free l s (by omega)) tk
    exact r.trans (same_side hr q (free _ v (by omega)) (free _ le le_rfl) (h.step (by omega)))

lemma ApexRim.through_zero (h : ApexRim R x u) (hr : Neighbours R) (q : fence R U K)
    (free : ∀ l, l ≤ i ∨ j ≤ l → u l ∉ K) : u i ∈ U ↔ u j ∈ U := by
  have hn := i.isLt
  let f : Fin n := ⟨0,by omega⟩
  let g : Fin n := ⟨n-1,by omega⟩
  have fv : f.val = 0 := rfl
  have gv : g.val = n-1 := rfl
  have a := h.along hr q (show f ≤ i by omega) (fun l _ r => free l (.inl r))
  have b := h.along hr q (show j ≤ g by omega) (fun l r _ => free l (.inr r))
  have c := same_side hr q (free g (.inr (by omega))) (free f (.inl (by omega)))
    (h.close (by omega) fv)
  exact a.symm.trans (c.symm.trans b.symm)

end Frontier

end Xinghan.Plane
