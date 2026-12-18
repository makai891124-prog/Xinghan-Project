import RealProbeParity
import Minimax

/-! Timing of the encoder and temporal priority of branch information. -/
open Fourth Sixth.Response Seventh.Turn
noncomputable section
namespace Eighth

variable {G : Type} [AddCommGroup G] (A B : AddSubgroup G)

/-- The encoder sees the target alone. Each branch chooses its own correction
after it sees the label. -/
def EarlyCode (K : ℕ) : Prop :=
  ∃ (e : G → Fin K) (a b : Fin K → G),
    ∀ x, x - a (e x) ∈ A ∧ x - b (e x) ∈ B

/-- Even two separate decoders cannot reduce the capacity needed by a sender who
does not yet know the branch. Pick one target for each used label. -/
theorem early_equiv (K : ℕ) :
    EarlyCode A B K ↔ (∃ c : Fin K → G, ∀ x : G, ∃ i, x - c i ∈ A ∧ x - c i ∈ B) := by
  classical
  constructor
  · rintro ⟨e,a,b,h⟩
    have hit (i : Fin K) : ∃ y, (∃ x, e x = i) → e y = i := by
      by_cases h' : ∃ x, e x = i
      · obtain ⟨x,hx⟩ := h'
        exact ⟨x,fun _ => hx⟩
      · exact ⟨0,fun hi => (h' hi).elim⟩
    choose c hc using hit
    refine ⟨c,fun x => ⟨e x,?_⟩⟩
    have hc' := h (c (e x))
    rw [hc _ ⟨x,rfl⟩] at hc'
    exact ⟨by simpa using A.sub_mem (h x).1 hc'.1,
      by simpa using B.sub_mem (h x).2 hc'.2⟩
  · rintro ⟨c,hc⟩
    choose e he using hc
    exact ⟨e,c,c,he⟩

theorem early_code [Finite (G ⧸ A)] [Finite (G ⧸ B)] (K : ℕ) :
    EarlyCode A B K ↔ (A ⊓ B).index ≤ K :=
  (early_equiv A B K).trans (early_library A B K)

/-- The corresponding encoder when the branch is already available can choose
either lookup in the same fixed physical library. -/
def LateCode (K : ℕ) : Prop :=
  ∃ (a : Fin K → G) (e d : G → Fin K),
    ∀ x, x - a (e x) ∈ A ∧ x - a (d x) ∈ B

private theorem lookup (S : AddSubgroup G) {K : ℕ} (a : Fin K → G) :
    Function.Surjective (QuotientAddGroup.mk' S ∘ a) ↔ ∀ x, ∃ i, x - a i ∈ S := by
  constructor
  · intro h x
    obtain ⟨i,hi⟩ := h (QuotientAddGroup.mk' S x)
    exact ⟨i,QuotientAddGroup.eq_iff_sub_mem.mp hi.symm⟩
  · intro h y
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective S y
    obtain ⟨i,hi⟩ := h x
    exact ⟨i,(QuotientAddGroup.eq_iff_sub_mem.mpr hi).symm⟩

theorem late_code [Finite (G ⧸ A)] [Finite (G ⧸ B)] (K : ℕ) :
    LateCode A B K ↔ max A.index B.index ≤ K := by
  rw [← shared_library A B K]
  constructor
  · rintro ⟨a,e,d,h⟩
    exact ⟨a,(lookup A a).mpr (fun x => ⟨e x,(h x).1⟩),
      (lookup B a).mpr (fun x => ⟨d x,(h x).2⟩)⟩
  · rintro ⟨a,ha,hb⟩
    choose e he using (lookup A a).mp ha
    choose d hd using (lookup B a).mp hb
    exact ⟨a,e,d,fun x => ⟨he x,hd x⟩⟩

/-- A scalar merge rule is forced only under monotonicity, idempotence and
simultaneous feasibility, which early lookup need not obey. -/
theorem scalar_merge (F : ℕ → ℕ → ℕ)
    (mono : ∀ a b c d, a ≤ c → b ≤ d → F a b ≤ F c d)
    (idem : ∀ n, F n n = n)
    (feas : ∀ a b, a ≤ F a b ∧ b ≤ F a b) :
    ∀ a b, F a b = max a b := by
  intro a b
  apply le_antisymm
  · exact (mono a b _ _ (le_max_left a b) (le_max_right a b)).trans_eq (idem _)
  · exact max_le (feas a b).1 (feas a b).2

/-- Reversal of the capacity ranking within the two elliptic types. -/
theorem square_hex_reversal {T : Op} (h : T^2 = -1) :
    loadMax T 2 = 5 ∧ loadMax hex 2 = 7 ∧ earlyCost T 2 = 25 ∧ earlyCost hex 2 = 21 := by
  rw [exact_load T (square_surj h) (by decide : (1:ℤ) ≤ 2),
    exact_load hex hex_reversible (by decide : (1:ℤ) ≤ 2), (square_trace h).1,
    (square_trace h).2, show det hex = 1 by decide, show tr hex = 1 by decide,
    (square_cost h 2).1 ⟨1,by decide⟩,hex_cost]
  norm_num

private theorem common_one_pell : common pell 1 = (minus pell 1).range := by
  apply sup_eq_right.mpr
  rintro _ ⟨x,rfl⟩
  have hh : pell (pell x) = (2:ℤ) • pell x + x := by
    change (pell^2 : Op) x = _
    rw [cayley, show tr pell = 2 by decide, show det pell = -1 by decide,
      neg_one_zsmul,sub_neg_eq_add]
    rfl
  refine ⟨-pell x,?_⟩
  change (1:ℤ) • (-pell x) - pell (-pell x) = (1:ℤ) • x + pell x
  rw [one_zsmul,one_zsmul,map_neg,hh,two_smul]
  abel

/-- Neither elliptic type is optimal for all reversible operations in the
early-encoding protocol: the Pell matrix beats both at reuse count three. -/
theorem pell_counterexample {T : Op} (h : T^2 = -1) :
    loadMax T 3 = 10 ∧ loadMax pell 3 = 14 ∧
    earlyCost T 3 = 50 ∧ earlyCost hex 3 = 91 ∧ earlyCost pell 3 = 14 := by
  have hp := cost_product pell 3
  rw [common_period pell pell_reversible 3 1 1 (by decide),common_one_pell,
    image_card,show |det (minus pell 1)| = 2 by decide,show det pell = -1 by decide,
    show tr pell = 2 by decide] at hp
  have he := (square_cost h 3).2 ⟨1,by decide⟩
  rw [exact_load T (square_surj h) (by decide : (1:ℤ) ≤ 3),
    exact_load pell pell_reversible (by decide : (1:ℤ) ≤ 3), (square_trace h).1,
    (square_trace h).2, show det pell = -1 by decide, show tr pell = 2 by decide,hex_cost]
  norm_num at hp he ⊢
  omega

end Eighth
