import PeakBill
namespace Xinghan.Absorb.Code
open PrimeStep Finset
open scoped Classical
variable {k : ℕ} {S A : Finset ℕ} {x y : ℕ}

/-- Ordered rows, repetition allowed. -/

def InSet (u : Fin k → ℕ) (S : Finset ℕ) := ∀ i, u i ∈ S
def wt (u : Fin k → ℕ) := ∑ i, u i
def occ (u : Fin k → ℕ) (x : ℕ) := ∑ i, if u i = x then 1 else 0
def replaceAt (x y : ℕ) (u : Fin k → ℕ) := fun i => if u i = x then y else u i

def Separated (k : ℕ) (S : Finset ℕ) := ∀ u v : Fin k → ℕ,
  InSet u S → InSet v S → wt u = wt v → ∀ x, occ u x = occ v x

theorem occ_le (u : Fin k → ℕ) : occ u x ≤ k := by
  calc
    _ ≤ ∑ _i : Fin k, 1 := sum_le_sum (fun i _ => by split <;> simp)
    _ = _ := by simp

theorem mass (u : Fin k → ℕ) (x y : ℕ) :
    wt (replaceAt x y u) + occ u x * x = wt u + occ u x * y := by
  unfold wt occ
  rw [sum_mul,sum_mul,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : u i = x
  · simp [replaceAt,h,add_comm]
  simp [replaceAt,h]

theorem new_count (u : Fin k → ℕ) (h : y ≠ x) :
    occ (replaceAt x y u) y = occ u x + occ u y := by
  unfold occ
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases a : u i = x
  · simp [replaceAt,a,Ne.symm h]
  simp [replaceAt,a]

theorem into_old {u : Fin k → ℕ} (hu : InSet u (insert x S)) (hy : y ∈ S) :
    InSet (replaceAt x y u) S := by
  intro i
  unfold replaceAt
  split
  · exact hy
  · rename_i n
    exact (mem_insert.mp (hu i)).resolve_left n

theorem mismatch (a : Separated k S) (b : ¬Separated k (insert x S)) :
    ∃ u v : Fin k → ℕ, InSet u (insert x S) ∧ InSet v (insert x S) ∧
    wt u = wt v ∧ occ v x < occ u x := by
  unfold Separated at b
  push Not at b
  obtain ⟨u,v,hu,hv,e,y,n⟩ := b
  have yn : y ∈ insert x S := by
    by_contra w
    have f : ∀ i, u i ≠ y := fun i k => w (k ▸ hu i)
    have g : ∀ i, v i ≠ y := fun i k => w (k ▸ hv i)
    exact n (by simp [occ,f,g])
  rcases lt_trichotomy (occ u x) (occ v x) with l|l|l
  · exact ⟨v,u,hv,hu,e.symm,l⟩
  · rcases mem_insert.mp yn with h|g
    · subst y; exact (n l).elim
    have h : y ≠ x := by rintro rfl; contradiction
    have eq : wt (replaceAt x y u) = wt (replaceAt x y v) := by
      have z := mass u x y
      rw [l,e,←mass] at z
      exact Nat.add_right_cancel z
    have q := a _ _ (into_old hu g) (into_old hv g) eq y
    rw [new_count u h,new_count v h,l] at q
    exact (n (Nat.add_left_cancel q)).elim
  exact ⟨u,v,hu,hv,e,l⟩

/-- A denominator at most k, and two rows of length k over S with zero padding. -/
def Generated (k : ℕ) (S : Finset ℕ) (x : ℕ) :=
  ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ u v : Fin k → ℕ, InSet u (insert 0 S) ∧ InSet v (insert 0 S) ∧
    j*x + wt u = wt v

theorem encode (a : Separated k S) (b : ¬Separated k (insert x S)) : Generated k S x := by
  obtain ⟨u,v,hu,hv,e,l⟩ := mismatch a b
  have into {w : Fin k → ℕ} (h : InSet w (insert x S)) : InSet (replaceAt x 0 w) (insert 0 S) :=
    into_old (fun i => (insert_subset_insert x (subset_insert 0 S)) (h i)) (mem_insert_self _ _)
  refine ⟨occ u x-occ v x,by omega,
    (Nat.sub_le _ _).trans (occ_le u),_,_,into hu,into hv,?_⟩
  have i := mass u x 0
  have j := mass v x 0
  rw [Nat.sub_mul]
  have d := Nat.mul_le_mul_right x l.le
  simp only [mul_zero,add_zero] at i j
  omega

theorem extract (A : Finset ℕ) (k : ℕ) :
    ∃ S ⊆ A, Separated k S ∧ ∀ x ∈ A, x ∉ S → Generated k S x := by
  let P := A.powerset.filter (Separated k)
  have h : Separated k ∅ := by
    intro u v hu hv _ x
    have a : u=v := funext fun i => (notMem_empty _ (hu i)).elim
    rw [a]
  have pos : P.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),h⟩⟩
  obtain ⟨S,hS,mx⟩ := exists_max_image P card pos
  obtain ⟨a,b⟩ := mem_filter.mp hS
  have sub := mem_powerset.mp a
  refine ⟨S,sub,b,fun x hx nx => encode b ?_⟩
  intro d
  have e := mx (insert x S) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx sub),d⟩)
  rw [card_insert_of_notMem nx] at e
  omega



def val (u : Fin k → S) := fun i => (u i : ℕ)

theorem fiber (u : Fin k → S) (x : S) :
    Fintype.card {i // u i = x} = occ (val u) x := by
  rw [Fintype.card_subtype]
  simp [occ,val]

theorem perm (h : Separated k S) (u v : Fin k → S) (e : wt (val u) = wt (val v)) :
    ∃ σ : Equiv.Perm (Fin k), u ∘ σ = v := by
  have q := h _ _ (fun i => (u i).property) (fun i => (v i).property) e
  let g (x : S) : {i // v i = x} ≃ {i // u i = x} :=
    Fintype.equivOfCardEq (by rw [fiber,fiber]; exact (q x).symm)
  exact ⟨Equiv.ofFiberEquiv g,funext (Equiv.ofFiberEquiv_map g)⟩

noncomputable def energy (k : ℕ) (S : Finset ℕ) :=
  (univ.filter fun p : (Fin k → S) × (Fin k → S) => wt (val p.1) = wt (val p.2)).card

theorem energy_bound (h : Separated k S) :
    energy k S ≤ k.factorial * S.card ^ k := by
  let F : (Equiv.Perm (Fin k) × (Fin k → S)) → (Fin k → S) × (Fin k → S) :=
    fun p => (p.2,p.2 ∘ p.1)
  have a : (univ.filter fun p : (Fin k → S) × (Fin k → S) => wt (val p.1) = wt (val p.2)) ⊆
      univ.image F := by
    rintro ⟨u,v⟩ w
    obtain ⟨σ,e⟩ := perm h u v (mem_filter.mp w).2
    exact mem_image.mpr ⟨(σ,u),mem_univ _,Prod.ext rfl e⟩
  refine le_trans ((card_le_card a).trans card_image_le) ?_
  simp [Fintype.card_prod,Fintype.card_perm]

/-- The energy estimate for the image of any subset of the exceptional centers
under doubling, already transported back to the vertex scale. -/
def SmallEnergy (k X : ℕ) (δ : ℝ) :=
  ∀ S : Finset ℕ, (∀ x ∈ S, Root x ∧ X ≤ x ∧ x ≤ 2*X) →
    energy k S ≤ k.factorial * S.card ^ k →
      (S.card : ℝ)^k ≤ (k.factorial:ℝ)*(2*(X:ℝ))^δ

theorem compression {X : ℕ} {δ : ℝ} (ext : SmallEnergy k X δ)
    (ha : ∀ x ∈ A, Root x ∧ X ≤ x ∧ x ≤ 2*X) :
    ∃ S ⊆ A, (S.card : ℝ)^k ≤ (k.factorial:ℝ)*(2*(X:ℝ))^δ ∧
      ∀ x ∈ A, x ∉ S → Generated k S x := by
  obtain ⟨S,sub,h,g⟩ := extract A k
  exact ⟨S,sub,ext S (fun x hx => ha x (sub hx)) (energy_bound h),g⟩

end Xinghan.Absorb.Code

#print axioms Xinghan.Absorb.Code.compression

