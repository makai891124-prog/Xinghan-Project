import LateOpen

namespace Xinghan.Late
open PrimeStep PeakDescent Orbit Absorb GapLift TwinGate PrimeRows Finset Filter
open scoped Classical

variable {p q r m x y z a b t N B H : ℕ} {c θ C : ℝ}

theorem rooted (g : Root m) (t : Ray x m) : ∃ r ≤ x, First r m := by
  have can : ∃ r, Ray r m := ⟨x,t⟩
  exact ⟨_,Nat.find_min' can t,first_iff.mpr ⟨g,Nat.find_spec can,fun _ v => Nat.find_min' can v⟩⟩

theorem ranked (g : Root m) (a : Link H m x) (u : m ≠ x) : ∃ r, First r m := by
  cases a.symm with
  | stop => contradiction
  | up f => exact (g.2 ((split_iff g.1).mpr ⟨_,f⟩)).elim
  | down f =>
    obtain ⟨r,_,v⟩ := rooted g ((ray_iff (g.1.trans f.lt)).mpr f)
    exact ⟨r,v⟩

def LowerEnd (p B x : ℕ) := Link B x 0 ∨ ∃ s n, First s n ∧ s+n < p ∧ Link B x n

theorem Prior_descent (l : x ≤ B) (a : ¬Fresh p x) : LowerEnd p B x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases b : x ≤ 2
    · exact .inl (subpath l (baseGround b))
    have c : 2 < x := by omega
    have w : Prior p (2*x) := Classical.byContradiction fun i => a ⟨c,i⟩
    obtain ⟨y,t,u⟩ := prior_iff.mp w
    have step : ∀ z, Fall x z → x+z < p → LowerEnd p B x := by
      intro z f d
      have k := ih z f.lt (f.lt.le.trans l) (fun v =>
        v.2 (prior_iff.mpr ⟨x,.inr ((ray_iff c).mpr f),by omega⟩))
      have j : Link B x z := .down f l .stop
      rcases k with k|⟨s,n,h,q,v⟩
      · exact .inl (j.trans k)
      exact .inr ⟨s,n,h,q,j.trans v⟩
    rcases t with g|g
    · exact step y (edge g) u
    by_cases s : Split x
    · obtain ⟨z,f⟩ := (split_iff c).mp s
      have := g.1
      have := f.lt
      exact step _ f (by omega)
    obtain ⟨r,k,v⟩ := rooted ⟨c,s⟩ g
    exact .inr ⟨r,x,v,by omega,.stop⟩

theorem rank_iff (l : x ≤ B) : Arrived p B x ↔ LowerEnd p B x := by
  constructor
  · rintro ⟨z,t,n⟩
    have k : z ≤ B := by
      by_cases j : z=x
      · omega
      exact t.symm.starts j
    rcases Prior_descent k n with v|⟨s,m,h,u,g⟩
    · exact .inl (t.trans v)
    exact .inr ⟨s,m,h,u,t.trans g⟩
  rintro (v|⟨s,m,h,u,g⟩)
  · exact ⟨0,v,fun k => by have := k.1;omega⟩
  exact ⟨m,g,fun k => k.2 (prior_iff.mpr ⟨s,.inr h.2.1,by omega⟩)⟩

/-- With an equal rank the opening test alone need not detect a tie. -/
def Tie (B : ℕ) := ∃ r m s n, First r m ∧ First s n ∧ m ≠ n ∧
  r+m=s+n ∧ Link B m n

def Event (B : ℕ) := ∃ r m H, H ≤ B ∧ OpenAt r m H

theorem event_of_lower (f : First r m) (l : m ≤ B)
    (u : LowerEnd (r+m) B m) : Event B := by
  obtain ⟨H,t,a⟩ := first_open f ((rank_iff l).mpr u)
  exact ⟨r,m,H,t,a⟩

theorem conflict_of_death (d : Death H m) (k : H ≤ B) : Event B ∨ Tie B := by
  have gm := d.root
  obtain ⟨l,_,w⟩ := d
  unfold Low at w
  push Not at w
  obtain ⟨z,t,o⟩ := w
  obtain ⟨n,f,h⟩ := least H z
  have u := h z f.symm
  have g := (t.trans f).mono k
  obtain ⟨r,a⟩ := ranked gm g (by omega)
  by_cases b : n=0
  · subst n
    exact .inl (event_of_lower a (by omega) (.inl g))
  obtain ⟨s,e⟩ := ranked (h.root (by omega) (by omega)) g.symm (by omega)
  rcases lt_trichotomy (r+m) (s+n) with v|v|v
  · exact .inl (event_of_lower e (by omega) (.inr ⟨r,m,a,v,g.symm⟩))
  · exact .inr ⟨r,m,s,n,a,e,by omega,v,g⟩
  exact .inl (event_of_lower a (by omega) (.inr ⟨s,n,e,v,g⟩))

theorem no_tie (h : ∀ x ≤ B, JoinAt x) : ¬Tie B := by
  rintro ⟨r,m,s,n,a,b,d,_,g⟩
  have z : Terminal m := fun y e => a.root.2 ((split_iff a.1).mpr ⟨y,e⟩)
  have v := propagate (stable (confluence.mp h)) g z (.stop _)
  cases v with
  | stop => contradiction
  | cons f _ => exact b.root.2 ((split_iff b.1).mpr ⟨_,f⟩)

theorem prefix_exact : (∀ x ≤ B, JoinAt x) ↔ ¬Event B ∧ ¬Tie B := by
  constructor
  · refine fun h => ⟨?_,no_tie h⟩
    rintro ⟨r,m,H,l,k⟩
    exact k.clash (h H l)
  rintro ⟨e,t⟩
  apply confluence.mpr
  intro H k h
  obtain ⟨m,d⟩ := merge_iff.mp h
  exact (conflict_of_death d k).elim e t

end Xinghan.Late

