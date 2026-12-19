import ForceProfile

namespace Xinghan.Recede
open PrimeStep PeakDescent PrimeRows Orbit Absorb Late InfiniteRows Finset Force
open scoped Classical
variable {S T : ℕ → Prop} {x y u v r s t p q m n k h B H : ℕ}

/-- A union of whole connected components after removing every vertex
with a descending path to zero. -/
structure Region (S : ℕ → Prop) : Prop where
  outside : ∀ x, S x → ¬Ground x
  lower : ∀ x y, Fall x y → S x → S y
  upper : ∀ x y, Fall x y → S y → ¬Ground x → S x

def Gate (S : ℕ → Prop) (r : ℕ) : Prop :=
  Ground r ∧ ∃ x, Fall r x ∧ S x

def Hits (S : ℕ → Prop) (r : ℕ) := ∃ x, S x ∧ Drain r x
def Before (S : ℕ → Prop) (H : ℕ) := ∀ r < H, ¬Gate S r
def Initial (S : ℕ → Prop) (H : ℕ) := Gate S H ∧ Before S H
def clash (r x y : ℕ) := Fall r x ∧ Fall r y ∧ ¬CanJoin x y

namespace Region
variable (a : Region S)
include a

theorem desc (d : Drain x y) (i : S x) : S y := by
  induction d with
  | stop => assumption
  | cons e _ ih => exact ih (a.lower _ _ e i)

theorem joins_hit (i : S x) (j : CanJoin x y) : Hits S y := by
  obtain ⟨t,l,k⟩ := j
  exact ⟨_,a.desc l i,k⟩

theorem hit_or_gate (d : Drain x y) (k : S y) :
    S x ∨ (Ground x ∧ ∃ r, Drain x r ∧ Gate S r) := by
  induction d with
  | stop => exact .inl k
  | @cons x z y e _ ih =>
    rcases ih k with u | ⟨g,r,d,t⟩
    · by_cases n : Ground x
      · exact .inr ⟨n,x,.stop _,n,z,e,u⟩
      exact .inl (a.upper _ _ e u n)
    exact .inr ⟨.cons e g,r,.cons e d,t⟩

theorem shrink (i : S x) (j : CanJoin x y) (n : ¬S y) :
    Ground y ∧ ∃ t, Drain y t ∧ Gate S t := by
  obtain ⟨z,q,d⟩ := a.joins_hit i j
  exact (a.hit_or_gate d q).resolve_left n

theorem separate (b : Before S H) (i : S x) (n : ¬S y) (l : y < H) : ¬CanJoin x y := by
  intro j
  obtain ⟨_,t,k,g⟩ := a.shrink i j n
  exact b t (lt_of_le_of_lt (drains_le k) l) g

theorem conflict (b : Before S H) (i : S x) (e : Fall r x) (f : Fall r y)
    (n : ¬S y) (l : y < H) : clash r x y :=
  ⟨e,f,a.separate b i n l⟩

theorem open_fails (g : Initial S H) : ¬JoinAt H := by
  obtain ⟨⟨k,x,e,i⟩,b⟩ := g
  intro j
  cases k with
  | stop => have := e.lt; omega
  | cons f d =>
    exact a.separate b i (fun q => a.outside _ q d) f.lt (j _ _ e f)

theorem starts (v : PrimeReach x) (i : S x) : ∃ H, Initial S H := by
  have z : ∃ r, Gate S r := by
    by_contra! b
    obtain ⟨B,t⟩ := reach_iff.mp v
    clear v
    induction t with
    | zero => exact a.outside 0 i (.stop _)
    | up e _ _ ih => exact ih (a.lower _ _ e i)
    | @down r x e _ _ ih =>
      by_cases k : Ground r
      · exact b r ⟨k,x,e,i⟩
      exact ih (a.upper _ _ e i k)
  exact ⟨_,Nat.find_spec z,fun _ v => Nat.find_min z v⟩

theorem no_gate (n : ∀ r, ¬Gate S r) (i : S x) : ¬PrimeReach x := by
  intro v
  obtain ⟨r,e⟩ := a.starts v i
  exact n r e.1

theorem retreat (g : Gate S r) (j : JoinAt r) (f : Fall r y) (v : Ground y) :
    ∃ t, Drain y t ∧ Gate S t := by
  obtain ⟨_,x,e,i⟩ := g
  exact (a.shrink i (j x y e f) (fun q => a.outside _ q v)).2

end Region

theorem extensive :
    (∀ x, PrimeReach x) ↔
      ∀ S, Region S → (∃ x, S x) → ∃ r, Initial S r ∧ ¬JoinAt r := by
  constructor
  · rintro h S a ⟨x,i⟩
    obtain ⟨r,v⟩ := a.starts (h x) i
    exact ⟨r,v,a.open_fails v⟩
  intro g x
  by_contra n
  have b : Region (fun t => ¬PrimeReach t) :=
    ⟨fun _ z v => z (reach_ground v),
     fun _ _ e k u => k ((step_iff e).mpr u),
     fun _ _ e k _ u => k ((step_iff e).mp u)⟩
  obtain ⟨r,⟨⟨d,y,e,i⟩,_⟩,_⟩ := g _ b ⟨x,n⟩
  exact i ((step_iff e).mp (reach_ground d))

end Xinghan.Recede
