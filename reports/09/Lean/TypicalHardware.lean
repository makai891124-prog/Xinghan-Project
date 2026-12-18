import TypicalResponse
import TypicalIndependent
import LibraryLimit

/-! The feedback controller is fixed. Optimize the integer number of physical
slots, allowing the decoder the entire raw word, not just its error flags. -/
open Seventh.Path Eighth.Reserve Sixth.Response Seventh.Turn Fourth Filter Topology
noncomputable section
namespace Ninth.Typical

variable {X Y : Op} {p δ : ℝ} {n : ℕ} {s : Finset (Word (n+1))}

def applied (X Y : Op) (p : ℝ) (a : Word (n+1)) :=
  compose X Y n (errors p a).1 (errors p a).2

def rawEarly (X Y : Op) (p : ℝ) (s : Finset (Word (n+1))) (K : ℕ) : Prop :=
  ∃ (e : Site → Fin K) (f : Word (n+1) → Fin K → Site),
    ∀ x a, a ∈ s → x - f a (e x) ∈ (applied X Y p a).range

def rawLate (X Y : Op) (p : ℝ) (s : Finset (Word (n+1))) (K : ℕ) : Prop :=
  ∃ f : Fin K → Site, ∀ a, a ∈ s → ∀ x, ∃ i, x - f i ∈ (applied X Y p a).range

def rawFeasible (X Y : Op) (early : Bool) (p : ℝ) (s : Finset (Word (n+1))) (K : ℕ) :=
  if early then rawEarly X Y p s K else rawLate X Y p s K

theorem project_feasible (early : Bool) (K : ℕ) :
    rawFeasible X Y early p s K ↔ Library.Feasible X Y early (s.image (errors p)) K := by
  classical
  cases early
  · change rawLate X Y p s K ↔ Library.WordLate X Y (s.image (errors p)) K
    constructor
    · rintro ⟨f,hf⟩
      refine ⟨f,?_⟩
      intro b hb
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
      exact hf a ha
    · rintro ⟨f,hf⟩
      exact ⟨f,fun _ ha => hf _ (Finset.mem_image_of_mem _ ha)⟩
  · change rawEarly X Y p s K ↔ Library.WordEarly X Y (s.image (errors p)) K
    constructor
    · rintro ⟨e,f,hf⟩
      have sel (w : Word n) : ∃ a : Word (n+1),
          w ∈ s.image (errors p) → a ∈ s ∧ errors p a = w := by
        by_cases h : w ∈ s.image (errors p)
        · obtain ⟨a,ha⟩ := Finset.mem_image.mp h
          exact ⟨a,fun _ => ha⟩
        · exact ⟨(true,fun _ => true),fun hh => (h hh).elim⟩
      choose rep sel' using sel
      refine ⟨e,fun w => f (rep w),?_⟩
      intro x w hw
      obtain ⟨ha,he⟩ := sel' w hw
      have t := hf x _ ha
      rw [applied,he] at t
      exact t
    · rintro ⟨e,f,hf⟩
      exact ⟨e,fun a => f (errors p a),fun x _ ha => hf x _ (Finset.mem_image_of_mem _ ha)⟩

def fitsRaw (X Y : Op) (early : Bool) (p δ : ℝ) (n K : ℕ) :=
  ∃ s : Finset (Word (n+1)), 1-δ ≤ mass p s ∧ rawFeasible X Y early p s K

def capacity (F : Library.Factors X Y) (early : Bool) (p δ : ℝ) (n : ℕ) :=
  Library.slots F early ((chosen (Seventh.Turn.count X) (Seventh.Turn.count Y)
    (Library.width F early) p δ n).image (errors p))

theorem capacity_eq (F : Library.Factors X Y) (early : Bool) (p : ℝ)
    (hd : 0 ≤ δ) (hD : δ < 1) (n : ℕ) :
    (capacity F early p δ n : ℝ) =
      minimum (Seventh.Turn.count X) (Seventh.Turn.count Y) (Library.width F early) p δ n := by
  exact Library.slots_eq F early ((retained_ne hD (minimum_spec _ _ _ _ hd _).1).image (errors p))

theorem fits_raw_iff (F : Library.Factors X Y) (early : Bool) (p : ℝ)
    (hd : 0 ≤ δ) (hD : δ < 1) (n K : ℕ) :
    fitsRaw X Y early p δ n K ↔ capacity F early p δ n ≤ K := by
  obtain ⟨hb,min⟩ := minimum_spec (Seventh.Turn.count X) (Seventh.Turn.count Y)
    (Library.width F early) p hd n
  rw [← Nat.cast_le (α := ℝ),capacity_eq F early p hd hD]
  constructor
  · rintro ⟨t,ht,hw⟩
    have u := (retained_ne hD ht).image (errors p)
    exact (min t ht).trans ((Library.feasible_iff F u early K).mp ((project_feasible early K).mp hw))
  · intro h
    have u := (retained_ne hD hb).image (errors p)
    exact ⟨_,hb,(project_feasible early K).mpr ((Library.feasible_iff F u early K).mpr h)⟩

theorem capacity_limit (F : Library.Factors X Y) (early : Bool)
    (hp : 0 ≤ p) (hP : p ≤ 1) (hd : 0 < δ) (hD : δ < 1) :
    Tendsto (fun n : ℕ => (capacity F early p δ n : ℝ) ^ (1/((n:ℝ)+1))) atTop
      (𝓝 ((Seventh.Turn.count X:ℝ)^err p * (Seventh.Turn.count Y:ℝ)^(1-err p))) := by
  obtain ⟨hy,hx,hv⟩ := Library.discrete_bounds F early
  simp only [capacity_eq F early p hd.le hD]
  exact response_limit hy hx hv hp hP hd hD

theorem capacity_no_failure (F : Library.Factors X Y) (early : Bool)
    (hp : 0 < p) (hP : p < 1) (n : ℕ) :
    (capacity F early p 0 n : ℝ) =
      ((Seventh.Turn.count X:ℝ) * Library.width F early) ^ (n+1) := by
  have h := (minimum_spec (Seventh.Turn.count X) (Seventh.Turn.count Y)
      (Library.width F early) p (le_refl 0) n).1
  rw [sub_zero] at h
  rw [capacity_eq F early p le_rfl zero_lt_one,minimum,bill,(no_failure hp hP _).mp h,
    image_all,cap,(extrema n).1,(extrema n).2]
  simp [mul_pow]

end Ninth.Typical
