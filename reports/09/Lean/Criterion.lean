import Spectral
import Angular
import Sufficiency
import Necessity

open Fourth Filter Topology MeasureTheory
noncomputable section
namespace Fifth

variable {s : Plan}

theorem mixes_of_diverges (hs : Diverges s) : Mixes s :=
  fun f hf hn hp => angular (spectral hs) f hf hn hp

theorem sufficient (hs : Diverges s) : Universal s :=
  suffices_all hs (mixes_of_diverges hs)

theorem criterion (s : Plan) : Universal s ↔ Diverges s :=
  ⟨fun h => converse (necessary (h witnessFee witness_ok)), sufficient⟩

theorem single_experiment (s : Plan) :
    Universal s ↔ Calibrates s witnessFee :=
  ⟨fun h => h witnessFee witness_ok, fun h => sufficient (converse (necessary h))⟩

theorem fourth_mode (s : Plan) : Universal s ↔ Dies s 4 :=
  ⟨fun h => necessary (h witnessFee witness_ok), fun h => sufficient (converse h)⟩

theorem single_pair_family (s : Plan) :
    Universal s ↔
      (∀ᶠ n in atTop, 0 < bill s witnessFee n reference) ∧
      ∀ x : Site, Tendsto (fun n => bill s witnessFee n [x,0] /
        bill s witnessFee n reference) atTop (𝓝 ‖embed x‖) := by
  constructor
  · intro h
    obtain ⟨pos,ht⟩ := h witnessFee witness_ok
    refine ⟨pos, fun x => ?_⟩
    simpa only [List.map_cons,List.map_nil,emb0,half_pair,dist_zero_right] using ht [x,0]
  · intro h
    exact sufficient (converse (obstruction (grid_to_circle_pairs h.1 h.2)))

/-- All measurable binary test families with finite pair charges, on arbitrary
sample spaces of the base universe. The reverse implication needs just Gates. -/
def AllBinary (s : Plan) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (q : Ω → Site → Bool),
    (∀ x y, Integrable (fun ω => cut (q ω) [x,y]) μ) →
    (∀ x y, charge μ q [x,y] = charge μ q [x-y,0]) →
    (∃ v : Site, ∃ c : ℝ, 0 < c ∧
      Tendsto (fun k : ℕ => charge μ q [k • v,0] / k) atTop (𝓝 c)) →
    Calibrates s (charge μ q)

theorem variable_limit (s : Plan) : AllBinary s ↔ Diverges s := by
  constructor
  · intro h
    exact converse (necessary (h Measure.count probes witness_integrable
      witness_ok.inv witness_ok.growth))
  · intro hs Ω inst μ q hi tr pos
    exact sufficient hs _ ⟨IsFee.integral μ q hi,tr,pos⟩

theorem witness_positive (s : Plan) (n : ℕ) : 0 < bill s witnessFee n reference := by
  have hp : 0 < bill s witnessFee n reference / expansion s n := by
    rw [standard]
    exact zero_lt_one.trans_le (taxi_avg_lower s n 1)
  simpa only [zero_mul] using (lt_div_iff₀ (expansion_pos s n)).mp hp

theorem fixed_pair_fails {s : Plan} (h : Summable (energy s)) :
    ∃ x : Site, ¬ Tendsto (fun n => bill s witnessFee n [x,0] /
      bill s witnessFee n reference) atTop (𝓝 ‖embed x‖) := by
  by_contra! he
  exact (criterion s).mp ((single_pair_family s).mpr
    ⟨Eventually.of_forall (witness_positive s), he⟩) h

end Fifth
