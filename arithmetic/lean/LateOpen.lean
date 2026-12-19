import LateBridge
import LateRegion

namespace Xinghan.Late
open PrimeStep PeakDescent Orbit Absorb GapLift TwinGate PrimeRows Finset Filter
open scoped Classical

variable {p q r m x y z a b t N B H : ℕ} {c θ C : ℝ}

def OpenAt (r m H : ℕ) := First r m ∧ r ≤ H ∧
  ¬Arrived (r+m) (H-1) m ∧ Arrived (r+m) H m

def Paired (r m H x y : ℕ) := Fall H x ∧ Fall H y ∧
  Link (H-1) m x ∧ Arrived (r+m) (H-1) y

theorem alone_before (f : First r m) (l : H < r) (a : Link H m x) : x=m := by
  induction a with
  | stop => rfl
  | @up a b e v _ ih =>
    subst b
    have k := (first_iff.mp f).2.2 _ ((ray_iff (f.1.trans e.lt)).mpr e)
    omega
  | @down a b e _ _ ih =>
    subst a
    exact (f.root.2 ((split_iff f.1).mpr ⟨b,e⟩)).elim

theorem start_bound (f : First r m) (a : Arrived (r+m) H m) : r ≤ H := by
  obtain ⟨z,t,k⟩ := a
  by_contra! b
  have := alone_before f b t
  subst z
  exact k ⟨f.1,f.2.2⟩

theorem first_open (f : First r m) (a : Arrived (r+m) B m) :
    ∃ H ≤ B, OpenAt r m H := by
  have z : ∃ n, Arrived (r+m) n m := ⟨B,a⟩
  have h := start_bound f (Nat.find_spec z)
  have := f.2.1.1
  exact ⟨_,Nat.find_min' z a,f,h,Nat.find_min z (by omega : Nat.find z-1 < Nat.find z),
    Nat.find_spec z⟩

theorem OpenAt.unique (h : OpenAt r m H) (k : OpenAt r m B) : H=B := by
  rcases lt_trichotomy H B with l|l|l
  · exact (k.2.2.1 (h.2.2.2.mono (by omega))).elim
  · exact l
  exact (h.2.2.1 (k.2.2.2.mono (by omega))).elim

/-- An old point can be chosen below the new peak, even if H ≤ p. -/
theorem lower_witness (f : First r m) (a : Arrived (r+m) H m) :
    ∃ z < H, Link H m z ∧ ¬Fresh (r+m) z := by
  have b := start_bound f a
  have k := f.2.1.1
  obtain ⟨z,g,n⟩ := a
  by_cases l : z=H
  · subst z
    have v : Prior (r+m) (2*H) :=
      Classical.byContradiction fun i => n ⟨by omega,i⟩
    obtain ⟨w,e,d⟩ := prior_iff.mp v
    rcases e with e|e
    · exact ⟨w,(edge e).lt,.down (edge e) le_rfl g,fun q =>
        q.2 (prior_iff.mpr ⟨H,.inr e,by omega⟩)⟩
    have := e.1
    omega
  have t : z < H := by
    by_cases h : z=m
    · omega
    have := g.symm.starts h
    omega
  exact ⟨z,t,g,n⟩

theorem OpenAt.witness (h : OpenAt r m H) : ∃ x y, Paired r m H x y := by
  obtain ⟨f,l,n,a⟩ := h
  obtain ⟨z,d,g,v⟩ := lower_witness f a
  have := f.2.1.1
  have i : Touch H m := Classical.byContradiction fun j =>
    n ⟨z,fixed (by omega) g j,v⟩
  have k : Touch H z := Classical.byContradiction fun j =>
    n ⟨z,(fixed d g.symm j).symm,v⟩
  obtain ⟨x,e,w⟩ := i
  obtain ⟨y,u,t⟩ := k
  exact ⟨x,y,e,u,w,z,t.symm,v⟩

theorem opening (f : First r m) (n : ¬Arrived (r+m) (H-1) m) :
    OpenAt r m H ↔ ∃ x y, Paired r m H x y := by
  refine ⟨OpenAt.witness,?_⟩
  rintro ⟨x,y,e,d,t,v⟩
  have a : Arrived (r+m) H m := (v.mono (by omega : H-1 ≤ H)).along
    (.down d le_rfl (.up e le_rfl (t.mono (by omega))))
  exact ⟨f,start_bound f a,n,a⟩

theorem OpenAt.clash (h : OpenAt r m H) : ¬JoinAt H := by
  obtain ⟨x,y,f,g,t,w⟩ := h.witness
  exact fun j => separate f g (fun z => h.2.2.1 (z.along t)) w (j _ _ f g)

theorem immediate (d : Immediate r m) : OpenAt r m r := by
  have := d.1.2.1.1
  exact ⟨d.1,le_rfl,fun a => by have := start_bound d.1 a;omega,
    r,.up (edge d.1.2.1) le_rfl .stop,fun k => k.2 d.2⟩

theorem direct_iff :
    Immediate r m ↔ OpenAt r m r ∧ ∃ y < m, Paired r m r m y := by
  constructor
  · intro d
    obtain ⟨y,k,g⟩ := (prior_upper d.1.2.1).mp d.2
    exact ⟨immediate d,y,k,edge d.1.2.1,edge g,.stop,y,.stop,fun n =>
      n.2 (prior_iff.mpr ⟨r,.inr g,by omega⟩)⟩
  rintro ⟨h,y,k,e,t,_⟩
  exact ⟨h.1,(prior_upper h.1.2.1).mpr
    ⟨y,k,(ray_iff (h.1.1.trans e.lt)).mpr t⟩⟩

theorem local_total : (∀ z, PrimeReach z) ↔
    ¬Isolated ∧ ∀ r m, First r m → ∃ H, OpenAt r m H := by
  constructor
  · intro a
    refine ⟨(reached_iff.mp a).1,fun r m f => ?_⟩
    obtain ⟨B,w⟩ := reached_signal (a m) (r+m)
    obtain ⟨H,_,k⟩ := first_open f w
    exact ⟨H,k⟩
  rintro ⟨i,b⟩
  apply reached_iff.mpr
  refine ⟨i,?_⟩
  rintro ⟨r,m,t,n⟩
  obtain ⟨H,h⟩ := b _ _ t.1.1
  exact (forever_iff t).mp n H h.2.2.2

end Xinghan.Late

