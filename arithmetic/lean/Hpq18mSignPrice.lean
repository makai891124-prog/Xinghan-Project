import Mathlib

namespace SignPrice

abbrev Bit := ZMod 2

def point (i t : ℕ) : Bit := if i = t then 1 else 0

def deg (u v : ℕ → ℕ) (S : Finset ℕ) (t : ℕ) :=
  ∑ e ∈ S, (point (u e) t + point (v e) t)

def route (u v : ℕ → ℕ) (b : ℕ → Bit) (S : Finset ℕ) (r i : ℕ) (a : Bit) :=
  (∑ e ∈ S, b e) = a ∧ ∀ t, deg u v S t = point r t + point i t

def conflict (u v : ℕ → ℕ) (b : ℕ → Bit) (S : Finset ℕ) :=
  (∑ e ∈ S, b e) = 1 ∧
    ∀ i : ℕ, Even ((S.filter (fun e => u e = i)).card + (S.filter (fun e => v e = i)).card)

def cost (w : ℕ → ℕ) (S : Finset ℕ) := ∑ e ∈ S, (w e : ℤ)

def orient (u v : ℕ → ℕ) (e i j : ℕ) :=
  (u e = i ∧ v e = j) ∨ (v e = i ∧ u e = j)

def act (a : Bit) (x : ℤ) := if a = 0 then x else -x

theorem twice : ∀ a : Bit, a+a = 0 := by decide
theorem bits : ∀ a : Bit, a = 0 ∨ a = 1 := by decide

variable {u v w : ℕ → ℕ} {b : ℕ → Bit} {i j r e : ℕ} {a : Bit} {S E : Finset ℕ}

theorem nonneg (w : ℕ → ℕ) (S : Finset ℕ) : 0 ≤ cost w S :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem degZero (u v : ℕ → ℕ) (S : Finset ℕ) (t : ℕ) :
    deg u v S t = 0 ↔
    Even ((S.filter (fun e => u e = t)).card + (S.filter (fun e => v e = t)).card) := by
  rw [← ZMod.natCast_eq_zero_iff_even,Nat.cast_add]
  simp only [deg,point,Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,mul_one]

theorem loop (u v : ℕ → ℕ) (b : ℕ → Bit) (S : Finset ℕ) (r : ℕ) :
    route u v b S r r 1 ↔ conflict u v b S := by
  simp only [route,twice,conflict,degZero]

def toggle (S : Finset ℕ) (e : ℕ) := if e ∈ S then S.erase e else insert e S

theorem flipSum (f : ℕ → Bit) (S : Finset ℕ) (e : ℕ) :
    (∑ d ∈ toggle S e, f d) = (∑ d ∈ S, f d) + f e := by
  unfold toggle
  split_ifs with h
  · rw [← Finset.add_sum_erase _ _ h]
    rw [add_comm (f e),add_assoc,twice,add_zero]
  · rw [Finset.sum_insert h,add_comm]

theorem flipPath (h : route u v b S r i a) (d : orient u v e i j) :
    route u v b (toggle S e) r j (a+b e) := by
  refine ⟨by rw [flipSum,h.1],fun t => ?_⟩
  have ht : point (u e) t + point (v e) t = point i t + point j t := by
    rcases d with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [add_comm]
  unfold deg
  rw [flipSum,ht]
  have hh := h.2 t
  unfold deg at hh
  rw [hh]
  linear_combination twice (point i t)

theorem flipFee (w : ℕ → ℕ) (S : Finset ℕ) (e : ℕ) :
    cost w (toggle S e) ≤ cost w S + w e := by
  unfold cost toggle
  split_ifs with h
  · rw [← Finset.add_sum_erase _ _ h]
    omega
  · rw [Finset.sum_insert h,add_comm]

theorem subFlip (hs : S ⊆ E) (he : e ∈ E) : toggle S e ⊆ E := by
  unfold toggle
  split
  · exact (Finset.erase_subset _ _).trans hs
  · exact Finset.insert_subset he hs

theorem departure (h : route u v b S r i a) (hne : r ≠ i) :
    ∃ e ∈ S, ∃ j : ℕ, orient u v e i j := by
  by_contra! no
  have hz : deg u v S i = 0 := by
    refine Finset.sum_eq_zero fun e he => ?_
    have hu : u e ≠ i := fun eq => no e he (v e) (Or.inl ⟨eq,rfl⟩)
    have hv : v e ≠ i := fun eq => no e he (u e) (Or.inr ⟨eq,rfl⟩)
    simp [point,hu,hv]
  rw [h.2] at hz
  simp [point,hne] at hz

theorem joinBound (x y z C D : ℤ) (a b : Bit)
    (h : |x - act b y| ≤ C) (h' : |z - act (a+b) y| ≤ D) :
    |z - act a x| ≤ D + C := by
  rcases bits a with rfl|rfl <;> rcases bits b with rfl|rfl <;>
    simp only [zero_add,add_zero,twice,act,ite_true,one_ne_zero,ite_false,abs_le] at h h' ⊢ <;> omega

theorem reverseBound {x y C : ℤ} {a : Bit} (h : |x - act a y| ≤ C) :
    |y - act a x| ≤ C := by
  rcases bits a with rfl|rfl <;>
    simp only [act,ite_true,one_ne_zero,ite_false,abs_le] at h ⊢ <;> omega

theorem cleanBound (p : ℕ → ℤ)
    (hp : ∀ e ∈ E, |p (u e) - act (b e) (p (v e))| ≤ 2 * (w e : ℤ))
    (hs : S ⊆ E) (clean : ∀ T ⊆ S, ¬ conflict u v b T)
    (h : route u v b S r i a) :
    |p r - act a (p i)| ≤ 2 * cost w S := by
  induction S using Finset.strongInductionOn generalizing i a with
  | _ S ih =>
    by_cases eq : r = i
    · subst i
      have ha : a = 0 := (bits a).resolve_right fun ha =>
        clean S (Finset.Subset.refl _) ((loop _ _ _ _ r).mp (ha ▸ h))
      simp only [ha,act,ite_true,sub_self,abs_zero]
      exact mul_nonneg (by decide) (nonneg _ _)
    obtain ⟨e,he,j,hed⟩ := departure h eq
    have d := flipPath h hed
    rw [toggle,ite_eq_left he] at d
    have sub := Finset.erase_subset e S
    have recu := ih (S.erase e) (Finset.erase_ssubset he) (sub.trans hs)
      (fun U hu => clean U (hu.trans sub)) d
    have he' : |p i - act (b e) (p j)| ≤ 2 * (w e : ℤ) := by
      rcases hed with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hp e (hs he)
      · exact reverseBound (hp e (hs he))
    have step := joinBound _ _ _ _ _ a _ he' recu
    refine step.trans ?_
    unfold cost
    rw [← Finset.add_sum_erase S _ he]
    omega

theorem upper (h : conflict u v b S) (hs : S ⊆ E)
    (hmin : ∀ U ⊂ S, ¬ conflict u v b U) (z : ℤ)
    (good : ∀ i ∈ E.image u ∪ E.image v, ∃ p : ℕ → ℤ,
      p i = z ∧ ∀ e ∈ E, |p (u e) - act (b e) (p (v e))| ≤ 2 * (w e : ℤ)) :
    z ≤ cost w S := by
  have ns : S.Nonempty := by
    by_contra hn
    have hz := h.1
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty] at hz
    exact zero_ne_one hz
  obtain ⟨e,he⟩ := ns
  obtain ⟨p,hz,hp⟩ := good (u e) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hs he)))
  have d := flipPath ((loop _ _ _ _ (u e)).mpr h) (e := e) (j := v e) (Or.inl ⟨rfl,rfl⟩)
  rw [toggle,ite_eq_left he] at d
  have recu := cleanBound p hp ((Finset.erase_subset _ _).trans hs)
    (fun U hu => hmin U (lt_of_le_of_lt hu (Finset.erase_ssubset he))) d
  have he' := hp e (hs he)
  unfold cost at recu ⊢
  rw [← Finset.add_sum_erase S _ he]
  rcases bits (b e) with eq|eq <;>
    simp only [eq,add_zero,twice,act,ite_true,one_ne_zero,ite_false,abs_le] at he' recu <;>
    omega

def feasible (E : Finset ℕ) (u v w : ℕ → ℕ) (b : ℕ → Bit)
    (z : ℤ) (r i : ℕ) (a : Bit) (d : ℤ) : Prop :=
  d = z ∨ ∃ S ⊆ E, route u v b S r i a ∧ cost w S = d

theorem minimum (E : Finset ℕ) (u v w : ℕ → ℕ) (b : ℕ → Bit)
    (z : ℤ) (r i : ℕ) (a : Bit) :
    ∃ d : ℤ, feasible E u v w b z r i a d ∧
      ∀ y, feasible E u v w b z r i a y → d ≤ y := by
  classical
  let A := insert z ((E.powerset.filter fun S => route u v b S r i a).image (cost w))
  have mem (y : ℤ) : y ∈ A ↔ feasible E u v w b z r i a y := by
    simp only [A,Finset.mem_insert,Finset.mem_image,Finset.mem_filter,Finset.mem_powerset,feasible,and_assoc]
  have na : A.Nonempty := ⟨z,(mem z).mpr (Or.inl rfl)⟩
  exact ⟨A.min' na,(mem _).mp (Finset.min'_mem _ _),fun y hy => A.min'_le _ ((mem y).mpr hy)⟩

theorem lower (w : ℕ → ℕ)
    (hmin : ∀ U ⊆ E, conflict u v b U → cost w S ≤ cost w U) (r : ℕ) :
    ∃ p : ℕ → ℤ, p r = cost w S ∧
      ∀ e ∈ E, |p (u e) - act (b e) (p (v e))| ≤ 2 * (w e : ℤ) := by
  classical
  let z := cost w S
  choose D hd hD using minimum E u v w b z r
  have zpos : 0 ≤ z := nonneg w S
  have h0 : D r 0 = 0 := by
    apply le_antisymm
    · apply hD
      refine Or.inr ⟨∅, Finset.empty_subset _,?_,?_⟩
      · simp [route,deg,twice]
      · simp [cost]
    · rcases hd r 0 with he|⟨T,_,_,he⟩
      · exact he.symm ▸ zpos
      · rw [← he]
        exact nonneg _ _
  have h1 : D r 1 = z := by
    refine le_antisymm (hD _ _ _ (Or.inl rfl)) ?_
    rcases hd r 1 with he|⟨T,ht,hr,he⟩
    · exact he.ge
    rw [← he]
    exact hmin T ht ((loop _ _ _ _ _).mp hr)
  have oneStep {i j e : ℕ} (a : Bit) (he : e ∈ E) (d : orient u v e i j) :
      D j (a+b e) ≤ D i a + (w e : ℤ) := by
    rcases hd i a with eq|⟨T,ht,hr,eq⟩
    · exact (hD _ _ _ (Or.inl rfl)).trans (by omega)
    · exact (hD _ _ _ (Or.inr ⟨_,subFlip ht he,flipPath hr d,rfl⟩)).trans (eq ▸ flipFee w T e)
  refine ⟨fun i => D i 1 - D i 0,by change D r 1 - D r 0 = z; rw [h0,h1,sub_zero],fun e he => ?_⟩
  have a := oneStep 0 he (i := u e) (j := v e) (Or.inl ⟨rfl,rfl⟩)
  have c := oneStep 1 he (i := u e) (j := v e) (Or.inl ⟨rfl,rfl⟩)
  have d := oneStep 0 he (i := v e) (j := u e) (Or.inr ⟨rfl,rfl⟩)
  have f := oneStep 1 he (i := v e) (j := u e) (Or.inr ⟨rfl,rfl⟩)
  rcases bits (b e) with eq|eq <;>
    simp only [eq,zero_add,add_zero,twice,act,ite_true,one_ne_zero,ite_false,abs_le] at a c d f ⊢ <;>
    omega

end SignPrice

open SignPrice

theorem Conjectures.Goldbach.Hpq18mSignPrice : (by
  classical
  exact
    ∀ (E : Finset ℕ) (u v : ℕ → ℕ) (b : ℕ → ZMod 2),
    let oddSet := fun T : Finset ℕ =>
      (∑ e ∈ T, b e) = 1 ∧
      ∀ i : ℕ, Even ((T.filter (fun e => u e = i)).card + (T.filter (fun e => v e = i)).card)

    ∀ w : ℕ → ℕ, (∃ T ⊆ E, oddSet T) →
    let cost := fun T : Finset ℕ => ∑ e ∈ T, (w e : ℤ)
    let good := fun z : ℤ => ∀ i ∈ E.image u ∪ E.image v, ∃ p : ℕ → ℤ,
      p i = z ∧ ∀ e ∈ E,
        |p (u e) - (if b e = 0 then p (v e) else -p (v e))| ≤ 2 * (w e : ℤ)
    ∃ T ⊆ E, oddSet T ∧ good (cost T) ∧
      (∀ U ⊆ E, oddSet U → cost T ≤ cost U) ∧
      ∀ z : ℤ, good z → z ≤ cost T) := by
  classical
  intro E u v b oddSet w hex cost good
  let A := E.powerset.filter oddSet
  obtain ⟨W,hs,hW⟩ := hex
  have ha : A.Nonempty := ⟨W,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,hW⟩⟩
  obtain ⟨T,ht,hmin⟩ := Finset.exists_min_image A cost ha
  let B := A.filter (fun U => cost U = cost T)
  have hb : B.Nonempty := ⟨T,Finset.mem_filter.mpr ⟨ht,rfl⟩⟩
  obtain ⟨S,hsb,small⟩ := Finset.exists_min_image B Finset.card hb
  obtain ⟨hsa,eq⟩ := Finset.mem_filter.mp hsb
  obtain ⟨hse,hodd⟩ := Finset.mem_filter.mp hsa
  have sub := Finset.mem_powerset.mp hse
  have best (U : Finset ℕ) (hu : U ⊆ E) (h : oddSet U) : cost S ≤ cost U := by
    rw [eq]
    exact hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hu,h⟩)
  have irreducible : ∀ U ⊂ S, ¬ conflict u v b U := by
    intro U hU h
    have hsub : U ⊆ E := hU.1.trans sub
    have hle : cost U ≤ cost S := Finset.sum_le_sum_of_subset_of_nonneg hU.1
      (fun i _ _ => by positivity)
    have hmem : U ∈ B := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub,h⟩, (hle.antisymm (best _ hsub h)).trans eq⟩
    exact (Finset.card_lt_card hU).not_ge (small U hmem)
  refine ⟨S,sub,hodd,fun r _ => ?_,best,fun z hz => ?_⟩
  · exact lower (u := u) (v := v) (b := b) (S := S) (E := E) w best r
  · exact upper (w := w) (u := u) (v := v) (b := b) hodd sub irreducible z hz

