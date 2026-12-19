import FixedFamily
import M03_FourierBooleanInfo
namespace Xinghan.StarBirth
open PrimeStep PeakDescent Orbit Absorb Relay Finset
open scoped Classical
variable {x y z u v a b i j q p d r t s m n k B D : ℕ}


variable {T U : Finset ℕ}

/-- The same table T must service all small prime labels on peak r. -/
def Covers (r : ℕ) (T : Finset ℕ) : Prop :=
  ∀ a, 3 ≤ a → a ≤ r → a.Prime → ∃ d ∈ T, (2*(r+d)-a).Prime

def ShiftHit (r x : ℕ) (T : Finset ℕ) (d : ℕ) : Prop :=
  d ∈ T ∧ ∃ y ∈ kids (r+d), r+d-y ≤ r ∧ Echo x (r+d-y)

def Tests (r x : ℕ) (T : Finset ℕ) : Prop := ∃ d, ShiftHit r x T d

def FirstRay (r x : ℕ) : Prop :=
  2 < x ∧ Ray r x ∧ ∀ t < r, ¬Ray t x

theorem revive (g : Covers r T) (e : Ray r x) (h : Split x) (k : 2 < x) : Tests r x T := by
  obtain ⟨p,q,u,v,i,j⟩ := h
  have := v.two_le
  have l : 3 ≤ q := by
    by_contra! a
    have := u.eq_two_or_odd
    omega
  have := e.1
  obtain ⟨d,t,b⟩ := g q l (by omega) v
  have c : Ray (r+d) (r+d-q) := by
    refine ⟨by omega,?_,?_⟩
    · rwa [show r+d+(r+d-q)=2*(r+d)-q by omega]
    rwa [show r+d-(r+d-q)=q by omega]
  have p1 := PrimeRows.edge c
  refine ⟨_,t,_,(kid (by omega : 2 < r+d)).mpr p1,by omega,Or.inl ⟨by omega,?_⟩⟩
  · rwa [show 2*x-(r+d-(r+d-q))=p by omega]

theorem no_first_echo (f : Fresh r x) (u : 2 < x) : ¬Tests r x T := by
  rintro ⟨d,_,y,e,b,w⟩
  have := f.1.lt
  have v := (echo_test ((ray_iff (by omega : 2 < r)).mpr f.1) u).mp f
  have k : Ray (r+d) y := (mem_filter.mp e).2
  have := k.1
  exact v _ ⟨by omega,by omega,k.2.2⟩ w

theorem ready (h : FirstRay r x) (g : Covers r T) :
    Tests r x T ↔ Split x := by
  obtain ⟨u,v,p⟩ := h
  refine ⟨fun z => ?_,fun s => revive g v s u⟩
  by_contra l
  have a := PrimeRows.edge v
  have f := (fresh_test a).mpr ⟨⟨u,l⟩,fun t j k =>
    p t j ((ray_iff (by have := k.lt;omega : 2 < t)).mpr k)⟩
  exact no_first_echo f u z

theorem include_original (a : Same x r) (b : 0 ∈ T) : Tests r x T := by
  obtain ⟨y,h,w⟩ := a
  refine ⟨0,b,y,by simpa using h,by omega,by simpa using w⟩

theorem enough (table : ℕ → Finset ℕ)
    (u : ∀ r x, FirstRay r x → Tests r x (table r)) :
    BinaryGoldbach ↔ ParallelogramRigidity := by
  have absent : ∀ r x, ¬Fresh r x := by
    intro r x h
    obtain ⟨z,b⟩ := (fresh_test h.1).mp h
    have := z.1
    have := h.1.lt
    have v : Ray r x := (ray_iff (by omega : 2 < r)).mpr h.1
    exact no_first_echo h z.1 (u r x ⟨z.1,v,fun t j g => b t j (PrimeRows.edge g)⟩)
  rw [stars_only]
  rintro ⟨r,a⟩
  rcases a with ⟨x,_,w,_,_⟩|w
  · exact (absent _ _ w).elim
  obtain ⟨x,v⟩ := w.1
  exact (absent _ _ (w.2 _ v)).elim

open DAS.MathToolkit.M03

noncomputable def bit (r x : ℕ) (T : Finset ℕ) (d : Bool3 → ℕ) (i : Bool3) : ℤ :=
  if ShiftHit r x T (d i) then 1 else 0

theorem recover (r x : ℕ) (T : Finset ℕ) (d : Bool3 → ℕ) (i : Bool3) :
    sumBool3 (fun s => walshHat3 (bit r x T d) s * chi3 s i) =
      if ShiftHit r x T (d i) then 8 else 0 := by
  rw [walsh3_inversion]
  unfold bit
  split <;> norm_num

theorem detects (r x : ℕ) (T : Finset ℕ) (d : Bool3 → ℕ) :
    (∃ s, walshHat3 (bit r x T d) s ≠ 0) ↔ ∃ i, ShiftHit r x T (d i) := by
  constructor
  · rintro ⟨s,h⟩
    by_contra! q
    exact h (by simp [walshHat3,sumBool3,bit,q])
  rintro ⟨i,h⟩
  by_contra! q
  have g := recover r x T d i
  simp [h,sumBool3,q] at g

theorem parse (r x : ℕ) (T : Finset ℕ) (d : Bool3 → ℕ) :
    sumBool3 (fun s => walshHat3 (bit r x T d) s * walshHat3 (bit r x T d) s) =
    8 * sumBool3 (bit r x T d) := by
  rw [walsh3_parseval]
  have h : (fun i => bit r x T d i * bit r x T d i) = bit r x T d := by
    funext i
    unfold bit
    split <;> norm_num
  rw [h]
end Xinghan.StarBirth

