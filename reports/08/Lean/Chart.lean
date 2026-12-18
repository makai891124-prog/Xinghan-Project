import FreeBatch
import HistoryLimit

open Filter Topology Fourth MeasureTheory
noncomputable section
namespace Eighth

abbrev Chart := ℂ ≃L[ℝ] ℂ

def put (A : Chart) : Site →+ ℂ where
  toFun x := A (embed x)
  map_zero' := by rw [emb0,map_zero]
  map_add' x y := by
    rw [← map_add]
    congr 1
    simp [embed]; ring

theorem put_ne (A : Chart) {u : Site} (hu : u ≠ 0) : put A u ≠ 0 := by
  intro h
  have e : embed u = embed 0 := by rw [emb0]; exact A.map_eq_zero_iff.mp h
  exact hu (by simpa only [read_emb] using congrArg readSite e)

def Keeps (A : Chart) (v : ℂ) : Prop :=
  ∀ x : Site, Grid (A.symm (v * put A x))

theorem keeps_mul (A : Chart) {a b : ℂ} (ha : Keeps A a) (hb : Keeps A b) : Keeps A (a*b) := by
  intro x
  have hh := ha (readSite (A.symm (b * put A x)))
  have he : put A (readSite (A.symm (b * put A x))) = b * put A x := by
    change A (embed _) = _
    rw [emb_read (hb x),A.apply_symm_apply]
  rwa [he,← mul_assoc] at hh

def move (A : Chart) (v : ℂ) (x : Site) := readSite (A.symm (v * put A x))

theorem moved (A : Chart) (v : ℂ) (h : Keeps A v) (x : Site) :
    put A (move A v x) = v * put A x := by
  change A (embed (readSite _)) = _
  rw [emb_read (h x),A.apply_symm_apply]

theorem move_zero (A : Chart) (v : ℂ) : move A v 0 = 0 := by
  simp [move,readSite]

def Batch.bill (b : Batch) (A : Chart) (d : List Site → ℝ) (xs : List Site) : ℝ :=
  ∑ i, b.w i * d (xs.map (move A (b.v i)))

def Fits (A : Chart) (s : ℕ → Batch) : Prop := ∀ n i, Keeps A ((s n).v i)

def Calibrates (A : Chart) (u : Site) (s : ℕ → Batch) (d : List Site → ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < (s n).bill A d [u,0]) ∧
  ∀ xs, Tendsto (fun n => (s n).bill A d xs / (s n).bill A d [u,0])
    atTop (𝓝 (hullHalfPerim (xs.map (put A)) / ‖put A u‖))

def Universal (A : Chart) (u : Site) (s : ℕ → Batch) : Prop :=
  ∀ d, Admissible d → Calibrates A u s d

def AllBinary (A : Chart) (u : Site) (s : ℕ → Batch) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (q : Ω → Site → Bool),
    (∀ x y, Integrable (fun ω => cut (q ω) [x,y]) μ) →
    (∀ x y, charge μ q [x,y] = charge μ q [x-y,0]) →
    (∃ v : Site, ∃ c : ℝ, 0 < c ∧
      Tendsto (fun k : ℕ => charge μ q [k • v,0] / k) atTop (𝓝 c)) →
    Calibrates A u s (charge μ q)

theorem binary_of_universal {A : Chart} {u : Site} {s : ℕ → Batch}
    (h : Universal A u s) : AllBinary A u s :=
  fun μ q hi ht hp => h _ ⟨IsFee.integral μ q hi,ht,hp⟩

end Eighth
