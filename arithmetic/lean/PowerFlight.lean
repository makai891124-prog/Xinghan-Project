import DirectLift

namespace Xinghan.Flight
open Surgery CutRange HardCluster Filter Finset
open scoped Classical
variable {P : ℕ → Prop} {x y z n d : ℕ} {A B : ℕ → Prop}

/-- In at most n directed edges, enter A. -/
inductive Into (P : ℕ → Prop) (A : ℕ → Prop) : ℕ → ℕ → Prop
  | hit {d x : ℕ} : A x → Into P A d x
  | step {d x y : ℕ} : Edge P x y → Into P A d y → Into P A (d+1) x

def Ends (P : ℕ → Prop) (m d : ℕ) := Into P (fun t => t = m) d

theorem pad (e : Into P A d x) (h : d ≤ n) : Into P A n x := by
  induction e generalizing n with
  | hit u => exact .hit u
  | step v _ ih =>
    cases n with
    | zero => omega
    | succ n => exact .step v (ih (by omega))

theorem combine (e : Into P A d x) (f : ∀ y, A y → Into P B n y) :
    Into P B (n+d) x := by
  induction e with
  | hit u => exact pad (f _ u) (by omega)
  | step v _ ih => exact .step v ih

theorem compress (e : Drop P x y) : Ends P y x x := by
  induction e with
  | stop => exact .hit rfl
  | step f _ ih => exact pad (.step f ih) (descend_lt f)

theorem realize (e : Ends P y d x) : Drop P x y := by
  unfold Ends at e
  induction e with
  | hit u => change _ = y at u; rw [u]; exact .stop _
  | step f _ ih => exact .step f ih

def tick (s X : ℕ) := Nat.log 2 (Nat.log 2 X) / s
def Epoch (s : ℕ) (g : ℕ → ℕ) :=
  Tendsto g atTop atTop ∧ ∀ᶠ X in atTop, g X < X ∧ tick s (g X) + 1 ≤ tick s X

/-- Local transfer from a sufficiently dense seed at one scale.
There is no target, path history or typicality assumption on A. -/
def Pulse (P : ℕ → Prop) (d : ℕ) (g : ℕ → ℕ) :=
  ∀ b : ℕ, ∀ᶠ X in atTop, ∀ A : ℕ → Prop, Enough A (g X) 1 →
    (failures (Into P A d) X).card * (Nat.log 2 X)^b < X

theorem induced {g : ℕ → ℕ} (x y : ℕ)
    (h : ∀ A, Enough A (g x) 1 →
      (failures (Into P A d) x).card * (Nat.log 2 x)^y < x)
    (m n l : ℕ) (seed : Enough (Ends P m n) (g x) 1) (bound : n+d ≤ l) :
    (failures (Ends P m l) x).card * (Nat.log 2 x)^y < x := by
  apply lt_of_le_of_lt _ (h _ seed)
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro z hz
  simp only [failures,mem_filter] at hz ⊢
  exact ⟨hz.1,fun t => hz.2 (pad (combine t (fun _ h => h)) bound)⟩

theorem speed {g : ℕ → ℕ} (pulse : Pulse P d g) (e : Epoch z g)
    {m : ℕ} (l : Live P m) :
    ∃ C : ℕ, ∀ b : ℕ, ∀ᶠ X in atTop,
      (failures (Ends P m (C + d * tick z X)) X).card * (Nat.log 2 X)^b < X := by
  obtain ⟨X₀,h₀⟩ := eventually_atTop.1 (l 1)
  obtain ⟨Y,hY⟩ := eventually_atTop.1
    (((pulse 1).and e.2).and (e.1.eventually (eventually_ge_atTop (X₀+4))))
  let C := 2*Y
  have enough (X : ℕ) (big : X₀ + 4 ≤ X) : Enough (Ends P m (C + d*tick z X)) X 1 := by
    induction X using Nat.strong_induction_on with
    | ind X ih =>
      apply enough_of_few (by omega) le_rfl
      by_cases t : Y ≤ X
      · obtain ⟨⟨w,f,u⟩,v⟩ := hY X t
        exact induced (g:=g) X 1 w m _ _ (ih _ f v)
          (by have := Nat.mul_le_mul_left d u; rw [mul_add,mul_one] at this; omega)
      apply lt_of_le_of_lt _ (h₀ X (by omega))
      apply Nat.mul_le_mul_right
      apply card_le_card
      intro r hr
      simp only [failures,mem_filter,band,mem_Ico] at hr ⊢
      exact ⟨hr.1,fun k => hr.2 (pad (compress k) (by dsimp [C];omega))⟩
  refine ⟨C,fun b => ?_⟩
  filter_upwards [pulse b,e.2,e.1.eventually (eventually_ge_atTop (X₀+4))] with X w u v
  exact induced (g:=g) X b w m _ _ (enough _ v)
    (by have := Nat.mul_le_mul_left d u.2; rw [mul_add,mul_one] at this; omega)
end Xinghan.Flight
