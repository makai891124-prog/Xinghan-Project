import RimProbeFibreCount

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {I V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}
variable {s r : Fin 6} {t : Six} {c : Hue}
variable {R : V → V → Prop} {x : V} {S : Finset V} {f : V → Hue}

def hereAt (c y : Hue) : ℤ := if y = c then 1 else 0

lemma here_nonneg (c y : Hue) : 0 ≤ hereAt c y := by unfold hereAt;split <;> decide

lemma here_pos {a c : Hue} : hereAt c a = 1 ↔ a = c := by
  unfold hereAt
  split <;> simp_all

lemma here_pair {a b : Hue} (c : Hue) (e : a ≠ b) : hereAt c a + hereAt c b ≤ 1 := by
  unfold hereAt
  split <;> split <;> first | decide | exact (e (by simp_all)).elim

lemma bucket_six (t : Six) (c : Hue) :
    ((bucket t c).card : ℤ) =
      hereAt c (t 0) + (hereAt c (t 1) + (hereAt c (t 2) +
        (hereAt c (t 3) + (hereAt c (t 4) + hereAt c (t 5))))) := by
  rw [bucket,← Finset.sum_boole]
  rw [show (Finset.univ : Finset (Fin 6)) = {0,1,2,3,4,5} from by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
  rfl

theorem bucket_max (g : nearSix t) (c : Hue) :
    (bucket t c).card ≤ 3 ∧
    ((bucket t c).card = 3 ↔
    (t 0 = c ∧ t 2 = c ∧ t 4 = c) ∨ (t 1 = c ∧ t 3 = c ∧ t 5 = c)) := by
  obtain ⟨u,v,w,x,y,z⟩ := g
  have a := here_pair c u
  have b := here_pair c v
  have d := here_pair c w
  have e := here_pair c x
  have m := here_pair c y
  have k := here_pair c z
  have l := bucket_six t c
  have i0 := here_nonneg c (t 0)
  have i1 := here_nonneg c (t 1)
  have i2 := here_nonneg c (t 2)
  have i3 := here_nonneg c (t 3)
  have i4 := here_nonneg c (t 4)
  have i5 := here_nonneg c (t 5)
  rw [← here_pos (a:=t 0),← here_pos (a:=t 1),← here_pos (a:=t 2),
    ← here_pos (a:=t 3),← here_pos (a:=t 4),← here_pos (a:=t 5)]
  omega

end Frontier

end Xinghan.Plane
