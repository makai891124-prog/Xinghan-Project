import RimProbeFieldMerge

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V K : Type} [CommRing K]
variable {i j k : Hue} {f g : V → Hue} {r : K} {z : Hue → K}
variable {E : Finset (V × V)} {A : Finset (V → Hue)}
variable {W : V → Hue → K} {p : (V → Hue) → K}


def splitsAt (r : K) (i j : Hue) (w : Hue → K) : Prop :=
  r ∣ w i + w j ∧ ∀ c, c ≠ i → c ≠ j → r ∣ w c

lemma splitsAt.merged (e : i ≠ j) {w : Hue → K} (s : splitsAt r i j w) (c : Hue) :
    r ∣ mergedW i j w c := by
  by_cases t : c = i
  · simpa [mergedW,t,e] using s.1
  by_cases u : c = j
  · simp [mergedW,u,e.symm]
  simpa [mergedW,t,u] using s.2 c t u

def joinedSites (U : Finset V) (i j : Hue) (W : V → Hue → K) (u : V) :=
  if u ∈ U then mergedW i j (W u) else W u

variable [Fintype V]

theorem cloudSum.once (t : indifferent i j p) (U : Finset V) (W : V → Hue → K) :
    cloudSum p (joinedSites U i j W) = cloudSum p W := by
  induction U using Finset.induction_on with
  | empty => simp [show joinedSites ∅ i j W = W by funext u; simp [joinedSites]]
  | @insert v S m ih =>
    have l : joinedSites (insert v S) i j W =
        fun u => if u = v then mergedW i j (joinedSites S i j W u) else joinedSites S i j W u := by
      funext u
      by_cases e : u = v <;> simp [joinedSites,e,m]
    rw [l,cloudSum.merge t,ih]

theorem cloudSum.divisible (t : indifferent i j p) (e : i ≠ j) (m : ∀ v, splitsAt r i j (W v)) :
    r ^ Fintype.card V ∣ cloudSum p W := by
  rw [←cloudSum.once t Finset.univ]
  unfold cloudSum
  refine Finset.dvd_sum fun f _ => dvd_mul_of_dvd_right ?_ _
  have a : r ^ Fintype.card V = ∏ _v : V, r := by simp
  rw [a]
  apply Finset.prod_dvd_prod_of_dvd
  intro v _
  simpa [joinedSites] using (m v).merged e (f v)
end Frontier

end Xinghan.Plane
