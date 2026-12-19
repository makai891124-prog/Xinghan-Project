import PeakDescent

/-! Four residue classes for the actual odd-prime graph. The only input
not proved here is the explicit quantitative degree estimate Plenty.
The classes encode four systems of linear forms in two variables. -/

namespace Xinghan.CutRange
open PrimeStep PeakDescent Finset Filter
open scoped Classical

def Small (f : ℕ → ℕ) : Prop :=
  ∀ a : ℕ, ∀ᶠ X : ℕ in atTop, f X * (Nat.log 2 X)^a < X

theorem Small.mono {f g : ℕ → ℕ} (h : Small g) (m : ∀ X, f X ≤ g X) : Small f := by
  intro a
  filter_upwards [h a] with X hx
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (m X)) hx

theorem small_zero : Small (fun _ => 0) := by
  intro a
  filter_upwards [eventually_ge_atTop (1:ℕ)] with X hx
  simpa using (show 0 < X by omega)

theorem Small.add {f g : ℕ → ℕ} (h : Small f) (k : Small g) :
    Small (fun X => f X + g X) := by
  intro a
  filter_upwards [h (a+1),k (a+1),eventually_ge_atTop (4:ℕ)] with X h1 h2 hx
  have hl : 2 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) hx
  rw [pow_succ, ← mul_assoc] at h1 h2
  have h3 := lt_of_le_of_lt (Nat.mul_le_mul_left _ hl) h1
  have h4 := lt_of_le_of_lt (Nat.mul_le_mul_left _ hl) h2
  rw [add_mul]
  omega

/-- At most d descending edges to zero. -/
def Route : ℕ → ℕ → Prop
  | 0, x => x = 0
  | d+1, x => x = 0 ∨ ∃ y, Fall x y ∧ Route d y

theorem Route.add {d x : ℕ} (h : Route d x) : Route (d+1) x := by
  induction d generalizing x with
  | zero =>
    rw [Route] at h
    rw [Route]
    exact Or.inl h
  | succ d ih =>
    rw [Route] at h
    rw [Route]
    rcases h with h|⟨y,e,r⟩
    · exact Or.inl h
    · exact Or.inr ⟨y,e,ih r⟩

theorem Route.ground {d x : ℕ} (h : Route d x) : Ground x := by
  induction d generalizing x with
  | zero =>
    rw [Route] at h
    exact h.symm ▸ Drain.stop 0
  | succ d ih =>
    rw [Route] at h
    rcases h with h|⟨y,e,r⟩
    · exact h.symm ▸ Drain.stop 0
    · exact .cons e (ih r)

theorem Route.next {d x y : ℕ} (e : Fall x y) (h : Route d y) : Route (d+1) x :=
  by rw [Route]; exact Or.inr ⟨y,e,h⟩

inductive Kind
  | B | A | D | C
open Kind

def Class : Kind → ℕ → Prop
  | B, x => x % 6 = 0
  | A, x => x % 6 = 1 ∨ x % 6 = 5
  | D, x => x % 6 = 3
  | C, x => x % 6 = 2 ∨ x % 6 = 4

def Gate : Kind → ℕ → ℕ → Prop
  | B, x, z => z % 6 = 1 ∧ 3 ≤ z ∧ z.Prime ∧ Ray x z
  | A, x, z => z % 6 = 0 ∧ Ray x z
  | D, x, z => z % 6 = 5 ∧ (2*z+3).Prime ∧ Ray x (z+3)
  | C, x, z => z % 6 = 3 ∧ Ray x z

noncomputable def band (X : ℕ) := Ico X (2*X)
noncomputable def options (k : Kind) (X x : ℕ) :=
  (band (X/8)).filter (Gate k x)
noncomputable def weak (k : Kind) (e : ℕ → ℕ) (X : ℕ) :=
  (band X).filter fun x => Class k x ∧ (options k X x).card ≤ e (X/8)
noncomputable def missing (k : Kind) (d X : ℕ) :=
  (band X).filter fun x => Class k x ∧ ¬Route d x
noncomputable def exceptions (X : ℕ) :=
  (band X).filter fun x => ¬Route 6 x

/-- Required degree estimate, purely about simultaneous primality.
In particular it does not mention connectivity or reachability. -/
def Plenty (k : Kind) : Prop :=
  ∀ e, Small e → Small (fun X => (weak k e X).card)

private theorem from_ray {x z : ℕ} (h : Ray x z) : Fall x z :=
  (ray_iff (by have := h.1; omega)).mp h

theorem start (h : Plenty B) : Small (fun X => (missing B 2 X).card) := by
  refine (h _ small_zero).mono fun X => card_le_card ?_
  intro x hx
  obtain ⟨hx,ck,bad⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hx,ck,le_of_not_gt ?_⟩
  intro t
  obtain ⟨z,hz⟩ := card_pos.mp t
  obtain ⟨_,h3,hp,ray⟩ := (mem_filter.mp hz).2
  have e : Ray z 0 := ⟨h3,by simpa using hp,by simpa using hp⟩
  exact bad (Route.next (from_ray ray) (Route.next (from_ray e) (show Route 0 0 by rfl)))

theorem pass {k l : Kind} {d b : ℕ} (h : Plenty k)
    (ih : Small (fun X => (missing l d X).card))
    (step : ∀ x z, Gate k x z → Class l z ∧ (Route d z → Route b x)) :
    Small (fun X => (missing k b X).card) := by
  refine (h _ ih).mono fun X => card_le_card ?_
  intro x hx
  obtain ⟨hx,ck,bad⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hx,ck,card_le_card ?_⟩
  intro z hz
  obtain ⟨hz,gate⟩ := mem_filter.mp hz
  obtain ⟨cz,f⟩ := step x z gate
  exact mem_filter.mpr ⟨hz,cz,mt f bad⟩

theorem six (h : ∀ k, Plenty k) : Small (fun X => (exceptions X).card) := by
  have sB := start (h B)
  have sA : Small (fun X => (missing A 3 X).card) := by
    apply pass (h A) sB
    intro x z g
    obtain ⟨r,e⟩ := g
    exact ⟨r, Route.next (from_ray e)⟩
  have sD : Small (fun X => (missing D 5 X).card) := by
    apply pass (h D) sA
    intro x z g
    obtain ⟨r,p,e⟩ := g
    have t : Ray (z+3) z := by
      refine ⟨le_rfl,?_,?_⟩
      · rwa [show z+3+z=2*z+3 by omega]
      · rw [show z+3-z=3 by omega]
        decide
    exact ⟨Or.inr r, fun h => Route.next (from_ray e) (Route.next (from_ray t) h)⟩
  have sC : Small (fun X => (missing C 6 X).card) := by
    apply pass (h C) sD
    intro x z g
    obtain ⟨r,e⟩ := g
    exact ⟨r,Route.next (from_ray e)⟩
  refine (((sB.add sA).add sD).add sC).mono fun X => ?_
  have sub : exceptions X ⊆
      (missing B 2 X ∪ missing A 3 X) ∪ missing D 5 X ∪ missing C 6 X := by
    intro x hx
    obtain ⟨hx,bad⟩ := mem_filter.mp hx
    have cases : Class B x ∨ Class A x ∨ Class D x ∨ Class C x := by
      simp only [Class]
      omega
    simp only [mem_union,missing,mem_filter,hx,true_and]
    rcases cases with b|a|d|c
    · exact .inl (.inl (.inl ⟨b,fun r => bad r.add.add.add.add⟩))
    · exact .inl (.inl (.inr ⟨a,fun r => bad r.add.add.add⟩))
    · exact .inl (.inr ⟨d,fun r => bad r.add⟩)
    · exact .inr ⟨c,bad⟩
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)) _))

end Xinghan.CutRange
