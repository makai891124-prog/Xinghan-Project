import ShiftCube
namespace Xinghan.StarBirth
open PrimeStep PeakDescent Orbit Absorb Relay Finset
open scoped Classical
variable {x y z u v a b i j q p d r t s m n k B D : ℕ}


open DAS.MathToolkit.M03

def Word : ℕ → Type
  | 0 => Unit
  | k+1 => Bool3 × Word k

def transform : (k : ℕ) → (Word k → ℤ) → Word k → ℤ
  | 0 => fun f i => f i
  | k+1 => fun f i => walshHat3 (fun a =>
      transform k (fun j => f (a,j)) i.2) i.1

theorem unique_code (k : ℕ) (f g : Word k → ℤ)
    (p : ∀ i, transform k f i = transform k g i) : ∀ i, f i = g i := by
  induction k with
  | zero => exact p
  | succ k ih =>
    rintro ⟨a,j⟩
    refine ih (fun t => f (a,t)) (fun t => g (a,t)) ?_ j
    intro t
    let u := fun b : Bool3 => transform k (fun i => f (b,i)) t
    let v := fun b : Bool3 => transform k (fun i => g (b,i)) t
    have l : walshHat3 u = walshHat3 v := funext fun b => p (b,t)
    have z := walsh3_inversion u a
    rw [l,walsh3_inversion] at z
    change u a = v a
    omega

theorem zero_code (k : ℕ) : ∀ i, transform k (fun _ => 0) i = 0 := by
  induction k with
  | zero => intro i; rfl
  | succ k ih =>
    rintro ⟨a,t⟩
    change walshHat3 (fun _ => transform k (fun _ => 0) t) a = 0
    simp [ih,walshHat3,sumBool3]

theorem signal (k : ℕ) (f : Word k → ℤ) :
    (∃ i, transform k f i ≠ 0) ↔ ∃ i, f i ≠ 0 := by
  constructor
  · rintro ⟨i,u⟩
    by_contra! h
    have j : f = fun _ => (0:ℤ) := funext h
    exact u (j.symm ▸ zero_code k i)
  rintro ⟨i,u⟩
  by_contra! h
  exact u (unique_code k f (fun _ => 0) (fun s => (h s).trans (zero_code k s).symm) i)

noncomputable def readings (r x : ℕ) (T : Finset ℕ) (d : Word k → ℕ) (i : Word k) : ℤ :=
  if ShiftHit r x T (d i) then 1 else 0

theorem tensor_test (r x : ℕ) (T : Finset ℕ) (d : Word k → ℕ)
    (h : ∀ u ∈ T, ∃ i, d i = u) :
    (∃ i, transform k (readings r x T d) i ≠ 0) ↔ Tests r x T := by
  rw [signal]
  constructor
  · rintro ⟨i,e⟩
    exact ⟨d i,Classical.byContradiction fun a => e (by simp [readings,a])⟩
  rintro ⟨u,v⟩
  obtain ⟨i,w⟩ := h u v.1
  exact ⟨i,by simp [readings,w,v]⟩

end Xinghan.StarBirth

