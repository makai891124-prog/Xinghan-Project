import DiskOrder

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {I : Type} [Fintype I] [LinearOrder I] {P Q : I → I → Prop} {i j k l : I}

/-- A complete group of blocks. -/
def whole (Q : I → I → Prop) (S : I → Prop) :=
  ∀ ⦃i j⦄, Q i j → S i → S j

def glow (b : Prop) : ℤ := if b then -1 else 1

lemma glow_pair (b : Prop) : glow b * glow b = 1 := by
  unfold glow
  split <;> decide

lemma glow_ne (b : Prop) : glow b ≠ 0 := by
  unfold glow
  split <;> decide

lemma glow_inj {a b : Prop} (e : glow a = glow b) : a ↔ b := by
  unfold glow at e
  split at e <;> split at e <;> first | omega | tauto

def stamp (P : I → I → Prop) (i : I) : ℤ :=
  glow (shuts P i) * glow (opens P i)

def diskPulse (P : I → I → Prop) (S : I → Prop) : ℤ :=
  ∏ j, if S j then stamp P j else 1

def evenBlocks (P Q : I → I → Prop) : Prop :=
  ∀ S, whole Q S → diskPulse P S = 1

omit [Fintype I] in
lemma turn_pair (a : Turn P i j) : opens P i ↔ shuts P j := by
  rcases a with t|⟨_,n,m⟩
  · exact iff_of_true (hop_start t) (hop_end t)
  · exact iff_of_false n m

omit [Fintype I] in
lemma turn_same (a : Turn P i j) : P i j := a.elim (fun t => t.same) And.left

lemma pulse_square (P : I → I → Prop) (S : I → Prop) : diskPulse P S * diskPulse P S = 1 := by
  unfold diskPulse
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  split
  · rw [stamp,mul_mul_mul_comm,glow_pair,glow_pair,one_mul]
  · rfl

lemma transported_even (z : DiskOrder Q)
    (p : ∀ ⦃i j⦄, Turn Q i j → (opens P i ↔ shuts P j)) : evenBlocks P Q := by
  intro S h
  let A := fun i => if S i then glow (shuts P i) else 1
  let B := fun i => if S i then glow (opens P i) else 1
  have q : (∏ i, B i) = ∏ i, A i := by
    rw [← Equiv.prod_comp (visits z) A]
    apply Finset.prod_congr rfl
    intro i _
    have e := turn_visits z i
    have d := turn_same e
    have w : S i ↔ S (visits z i) := ⟨h d,h (z.eqv.symm d)⟩
    unfold A B
    rw [propext w,propext (p e)]
  trans (∏ i, A i) * (∏ i, B i)
  · rw [diskPulse,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simp only [A,B,stamp]
    split <;> simp
  · rw [q,← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    unfold A
    split
    · apply glow_pair
    · rfl

lemma self_even (z : DiskOrder P) : evenBlocks P P :=
  transported_even z (fun _ _ => turn_pair)

lemma pulse_diff {S T : I → Prop} (h : ∀ i, S i → T i) (P : I → I → Prop) :
    diskPulse P T = diskPulse P S * diskPulse P (fun i => T i ∧ ¬ S i) := by
  unfold diskPulse
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases b : S i
  · simp [b,h i b]
  · simp [b]

def leftPulse (P : I → I → Prop) (i : I) := diskPulse P (· < i)
def rightPulse (P : I → I → Prop) (i : I) := diskPulse P (· ≤ i)
def bandSign (P : I → I → Prop) (i : I) : ℤ := leftPulse P i * glow (shuts P i)

lemma pulse_step (P : I → I → Prop) (i : I) :
    rightPulse P i = leftPulse P i * stamp P i := by
  rw [rightPulse,leftPulse,pulse_diff (S:=fun j => j < i) (fun _ t => le_of_lt t)]
  have e : (fun j => j ≤ i ∧ ¬ j < i) = (fun j => j = i) := by
    funext j
    exact propext ⟨fun h => le_antisymm h.1 (le_of_not_gt h.2),
      fun t => ⟨t.le,not_lt.mpr t.ge⟩⟩
  rw [e]
  congr 1
  unfold diskPulse
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ n
    exact ite_eq_right n
  · simp

lemma band_right (P : I → I → Prop) (i : I) :
    bandSign P i = rightPulse P i * glow (opens P i) := by
  rw [pulse_step,stamp,bandSign,mul_assoc,mul_assoc,glow_pair,mul_one]

end Xinghan.Plane
