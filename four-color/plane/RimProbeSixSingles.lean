import RimProbeBucketSix

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {I V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}
variable {s r : Fin 6} {t : Six} {c : Hue}
variable {R : V → V → Prop} {x : V} {S : Finset V} {f : V → Hue}

lemma names_even (v : Surjective t) :
    matchesByName t tripleCode ↔ t 0 = t 2 ∧ t 0 = t 4 := by
  constructor
  · rintro ⟨σ,rfl⟩
    exact ⟨rfl,rfl⟩
  rintro ⟨a,b⟩
  exact saturates_names v (palette (t 0) (t 1) (t 3) (t 5)) _
    (six_ext rfl rfl a rfl b rfl)

lemma names_odd (v : Surjective t) :
    matchesByName t oddThree ↔ t 1 = t 3 ∧ t 1 = t 5 := by
  constructor
  · rintro ⟨σ,rfl⟩
    exact ⟨rfl,rfl⟩
  rintro ⟨a,b⟩
  exact saturates_names v (palette (t 0) (t 1) (t 2) (t 4)) _
    (six_ext rfl rfl rfl a rfl b)

def tripleTally (t w : Six) : ℤ := if matchesByName t w then 1 else 0

theorem third_term (g : nearSix t) (v : Surjective t) (c : Hue) :
    (if (bucket t c).card = 3 then (1:ℤ) else 0) =
      (if t 0 = c then tripleTally t tripleCode else 0) +
      (if t 1 = c then tripleTally t oddThree else 0) := by
  simp only [tripleTally,(bucket_max g c).2,names_even v,names_odd v]
  by_cases i : t 0 = c
  · have j : t 1 ≠ c := fun k => g.1 (i.trans k.symm)
    simp [i,j,eq_comm (a:=c)]
  by_cases j : t 1 = c
  · simp [i,j,eq_comm (a:=c)]
  simp [i,j]

lemma singles_indicator (g : nearSix t) (v : Surjective t) (c : Hue) :
    (if (bucket t c).card = 1 then (1:ℤ) else 0) =
      2 - ((bucket t c).card:ℤ) + (if (bucket t c).card = 3 then 1 else 0) := by
  obtain ⟨i,e⟩ := v c
  have a := Finset.card_pos.mpr (show (bucket t c).Nonempty from ⟨i,bucket_mem.mpr e⟩)
  have b := (bucket_max g c).1
  split <;> split <;> omega

theorem six_alone_total (g : nearSix t) (v : Surjective t) :
    (∑ i, if alone t i then (1:ℤ) else 0) =
      2 + (tripleTally t tripleCode + tripleTally t oddThree) := by
  have n : Fintype.card Hue = 4 := by
    change Fintype.card (Bool × Bool) = 4
    rw [Fintype.card_prod,Fintype.card_bool]
  rw [bucket_singles]
  simp only [singles_indicator g v,third_term g v,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,bucket_total,n,Fintype.card_fin,nsmul_eq_mul]
  simp

end Frontier

end Xinghan.Plane
