import FifteenWheelReturn

/-!
两条回返沿同一条横档传播时，次数差严格不变。相差一与相差二分别给出不同的局部限制。
-/
namespace Xinghan.Marked.Wheel

theorem two_steps {r m v w k : Nat}
    (h : advance r m=some v) (b : advance r (m+k)=some w) :
    w=v+k := by
  obtain ⟨i,a,hi⟩ := (rule _ _ _).mp h
  obtain ⟨j,c,hj⟩ := (rule _ _ _).mp b
  unfold legal at hi hj
  omega

theorem gap_one (r m v : Nat) :
    (advance r m=some v ∧ advance r (m+1)=some (v+1)) ↔
    r=2*v ∧ m+v=1 := by
  simp only [rule,legal]
  constructor
  · rintro ⟨⟨u,b,a⟩,⟨w,z,c⟩⟩;omega
  intro h
  exact ⟨⟨2-m,by omega,by omega⟩,⟨1-m,by omega,by omega⟩⟩

theorem gap_two (r m v : Nat) :
    (advance r m=some v ∧ advance r (m+2)=some (v+2)) ↔
    r=1 ∧ m=0 ∧ v=0 := by
  simp only [rule,legal]
  constructor
  · rintro ⟨⟨u,b,a⟩,⟨w,z,c⟩⟩;omega
  intro h
  exact ⟨⟨2,by omega,by omega⟩,⟨0,by omega,by omega⟩⟩

variable {α : Type} (d r : α → Nat)

def tandem (s : List α) (i j k : Nat) :=
  march d r s i (j+k)=true ∧ march d r s (i+k) j=true

theorem tandem_step (x y : α) (s : List α) (i j k : Nat) :
    tandem d r (x::y::s) i j k ↔ ∃ v,
      (advance (r x) (d x+i)=some v ∧ advance (r x) (d x+i+k)=some (v+k)) ∧
      tandem d r (y::s) v j k := by
  rw [tandem,march,march,← Nat.add_assoc (d x)]
  cases a : advance (r x) (d x+i) with
  | none => simp
  | some v =>
    cases b : advance (r x) (d x+i+k) with
    | none => simp
    | some w => rw [two_steps a b];simp [tandem]

def tiles : List α → Nat → Prop
  | [],_ => True
  | x::s,i => (r x=2*(r x/2) ∧ d x+i+r x/2=1) ∧ tiles s (r x/2)

def unitBars (s : List α) := ∀ x∈s, r x=1 ∧ d x=0

theorem tiles_even {s : List α} {i} (h : tiles d r s i) {x} (m : x∈s) :
    r x=2*(r x/2) ∧ r x≤2 := by
  induction s generalizing i with
  | nil => simp at m
  | cons y s ih =>
    rw [tiles] at h
    rcases List.mem_cons.mp m with rfl|m
    · omega
    exact ih h.2 m

theorem small_gap (x : α) (s : List α) {a : α} (e : (x::s).getLast?=some a)
    (t : r a=2*(r a/2)) (i : Nat) :
    tandem d r (x::s) i (r a/2) 1 ↔ tiles d r (x::s) i := by
  induction s generalizing x i with
  | nil =>
    simp at e;subst a
    simp only [tandem,march,decide_eq_true_eq,tiles,and_true]
    omega
  | cons y s ih =>
    rw [tandem_step,tiles]
    simp only [gap_one,ih y e]
    constructor
    · rintro ⟨v,⟨l,k⟩,u⟩
      have w : v=r x/2 := by omega
      exact ⟨⟨by omega,by omega⟩,w ▸ u⟩
    intro u
    exact ⟨r x/2,u⟩

theorem large_gap (x : α) (s : List α) {a : α} (e : (x::s).getLast?=some a)
    (t : r a=1) (i : Nat) :
    tandem d r (x::s) i 0 2 ↔ i=0 ∧ unitBars d r (x::s) := by
  induction s generalizing x i with
  | nil =>
    simp at e;subst a
    simp [tandem,march,unitBars,t]
    omega
  | cons y s ih =>
    rw [tandem_step]
    simp only [gap_two,ih y e]
    have u : unitBars d r (x::y::s) ↔
        (r x=1 ∧ d x=0) ∧ unitBars d r (y::s) := by simp [unitBars]
    rw [u]
    constructor
    · rintro ⟨v,⟨l,k,z⟩,b,g⟩
      exact ⟨by omega,⟨l,by omega⟩,g⟩
    rintro ⟨k,⟨l,z⟩,g⟩
    exact ⟨0,⟨l,by omega,rfl⟩,rfl,g⟩

theorem returns_pair (s : List α) (a : α) (u v k : Nat)
    (h : starts (r a)=[(u+k,v),(u,v+k)]) :
    (returns s a d r).length=2 ↔
      march d r s v (u+k)=true ∧ march d r s (v+k) u=true := by
  cases h₀ : march d r s v (u+k) <;> cases h₁ : march d r s (v+k) u <;>
    simp [returns,h,h₀,h₁]

theorem cancellation {x a : α} {s : List α} (e : (x::s).getLast?=some a) :
    (returns (x::s) a d r).length=2 ↔
    tiles d r (x::s) (r a/2) ∨ unitBars d r (x::s) := by
  have m := List.mem_of_getLast? e
  by_cases b : r a=1
  · have p : ¬ tiles d r (x::s) (r a/2) := by
      intro h;have u := tiles_even d r h m;omega
    rw [or_iff_right p,← true_and (unitBars ..),← eq_self (0:Nat),
        ← large_gap _ _ _ _ e b]
    exact returns_pair _ _ _ _ 0 0 2 (by rw [b];rfl)
  have t : ¬ unitBars d r (x::s) := fun u => b (u a m).1
  rw [or_iff_left t]
  by_cases v : r a≤2
  · have p : r a=2*(r a/2) := by omega
    rw [← small_gap _ _ _ _ e p]
    exact returns_pair _ _ _ _ (r a/2) (r a/2) 1 (by
      rcases (show r a=0 ∨ r a=2 by omega) with u|u <;> rw [u] <;> rfl)
  have z : starts (r a)=[] := by
    obtain ⟨k,w⟩ : ∃ k, r a=k+3 := ⟨r a-3,by omega⟩
    rw [w];rfl
  have p : ¬ tiles d r (x::s) (r a/2) := fun u => v (tiles_even _ _ u m).2
  simp [returns,z,p]

end Xinghan.Marked.Wheel
