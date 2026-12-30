import RimProbePowerMap

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Canopy
variable {n : ℕ} {a b c : Hue} {u : List Hue} {P S : List Hue → Prop}
variable {V : Type} {R : V → V → Prop} {x : V} {p : Fin 5 → V}
variable {f : V → Hue} {K : Finset V} {w : Fin 5 → Hue} {s : Fin 5}

def ringTags (i j : Fin 5) := lockB (j-i)

abbrev PinSpace := Fin 5 → Hue

lemma ringTags.good (i : Fin 5) : goodWord (ringTags i) := by
  intro j
  have y := pentCode.good (false,true) (j-i)
  simpa only [ringTags,lockB,nxt,add_sub_right_comm] using y

lemma ringTags.hit (i : Fin 5) : Surjective (ringTags i) := by
  intro c
  obtain ⟨j,t⟩ : ∃ j, lockB j = c := by
    rcases four_plain c with rfl|rfl|rfl|rfl
    · exact ⟨1,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨2,rfl⟩
    exact ⟨4,rfl⟩
  exact ⟨j+i,by rwa [ringTags,add_sub_cancel_right]⟩

lemma ringTags.mark (i j : Fin 5) : spot (ringTags i) j ↔ j = i := by
  have d : ∀ t, spot lockB t ↔ t = 0 := by unfold spot;decide
  simp only [spot,ringTags,nxt,add_sub_right_comm]
  exact (d (j-i)).trans sub_eq_zero

lemma ringTags.inj : Injective (powerPin ringTags) := by
  intro i j e
  have l := congrFun e i
  change lockB (i-i) = lockB (j-i) at l
  rw [sub_self] at l
  have d : ∀ t, lockB 0 = lockB t → t = 0 := by decide
  exact (sub_eq_zero.mp (d _ l)).symm

theorem ringTags.exact (w : Fin 5 → Hue) :
    hasWord allApart (powerPin ringTags) w ↔ goodWord w ∧ Surjective w := by
  rw [power_word_iff]
  constructor
  · rintro ⟨i,σ,h,rfl⟩
    exact ⟨fun j => h.ne (ringTags.good i j),
      (Finite.injective_iff_surjective.mp h).comp (ringTags.hit i)⟩
  rintro ⟨t,m⟩
  obtain ⟨s,b⟩ := some_spot t
  have d : ∀ j, spot w j ↔ j = s := only_spot t b (fourWords.one_spot m b)
    (fun a => fourWords.one_spot m a (by rwa [nxt_cycle]))
  have v : agreeOn Finset.univ w (ringTags s) :=
    fun i _ k _ => spots_complete t (ringTags.good s)
      (fun i => (d i).trans (ringTags.mark s i).symm) i k
  obtain ⟨σ,l,q⟩ := v.align
  exact ⟨s,σ,l,funext fun j => q j (Finset.mem_univ _)⟩
end Frontier

end Xinghan.Plane
