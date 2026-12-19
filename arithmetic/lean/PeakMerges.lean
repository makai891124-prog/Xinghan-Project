import PeakLabels

namespace Xinghan.Absorb
open PrimeStep PeakDescent Orbit Finset
open scoped Classical
variable {B x y z m n r : ℕ}

theorem Root.quiet (h : Root m) : Low m m := by
  have u : ∀ z, ¬Fall m z := fun z e => h.2 ((split_iff h.1).mpr ⟨z,e⟩)
  intro y p
  induction p with
  | stop => exact le_rfl
  | up f k _ ih => exact ih.trans f.lt.le
  | @down v w f k _ ih =>
    have e : v=m := by omega
    subst v
    exact (u _ f).elim

theorem Root.lost (h : Root m) :
    (∃ r ≤ B, Death r m) ↔ ¬Low B m := by
  constructor
  · rintro ⟨r,b,d⟩ a
    exact d.2.2 (a.earlier b)
  intro e
  have hn : ∃ r, ¬Low r m := ⟨B,e⟩
  have p : m < Nat.find hn := lt_of_not_ge fun k => Nat.find_spec hn (h.quiet.earlier k)
  exact ⟨_,Nat.find_min' hn e,p,
    Classical.byContradiction (Nat.find_min hn (show Nat.find hn-1 < Nat.find hn by omega)),
    Nat.find_spec hn⟩

def Immortal (m : ℕ) := Root m ∧ ∀ r, ¬Death r m

theorem forever :
    Immortal m ↔ 0 < m ∧ ∀ B, Low B m := by
  constructor
  · rintro ⟨h,g⟩
    exact ⟨by have := h.1;omega,fun B => Classical.byContradiction fun a => by
      obtain ⟨r,_,d⟩ := h.lost.mpr a
      exact g _ d⟩
  rintro ⟨p,h⟩
  exact ⟨(h m).root le_rfl p,fun r d => d.2.2 (h r)⟩

theorem full :
    (∀ x, PrimeReach x) ↔ ∀ m, ¬Immortal m := by
  constructor
  · intro h m k
    obtain ⟨b,c⟩ := reach_iff.mp (h m)
    obtain ⟨p,l⟩ := forever.mp k
    exact p.not_ge (l b _ (link_zero.mpr c).symm)
  intro h x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases z : x=0
    · subst x
      exact (Cap.zero (B:=0)).ambient
    have bad : ¬∀ B, Low B x := fun a => h x (forever.mpr ⟨by omega,a⟩)
    unfold Low at bad
    push Not at bad
    obtain ⟨B,y,p,l⟩ := bad
    obtain ⟨D,d⟩ := reach_iff.mp (ih y l)
    exact ((p.symm.mono (le_max_left B D)).carry (d.mono (le_max_right _ _))).ambient

theorem initial_segment :
    (∀ x ≤ B, Cap B x) ↔ ∀ m ≤ B, Root m → ∃ r ≤ B, Death r m := by
  constructor
  · intro h m b k
    exact k.lost.mpr (fun l => by have := l _ (link_zero.mpr (h _ b)).symm;have := k.1;omega)
  intro h x hx
  obtain ⟨m,p,l⟩ := least B x
  have b := (l _ p.symm).trans hx
  by_cases e : m = 0
  · subst m
    exact link_zero.mp p.symm
  have u := l.root b (by omega)
  exact (u.lost.mp (h _ b u) l).elim

def Merge (r : ℕ) := ∃ u v, Fall r u ∧ Fall r v ∧ ¬Link (r-1) u v

theorem merge_iff : Merge r ↔ ∃ m, Death r m := by
  constructor
  · rintro ⟨u,v,f,g,w⟩
    obtain ⟨a,p,l⟩ := least (r-1) u
    obtain ⟨b,q,k⟩ := least (r-1) v
    have i : Hit r a := ⟨l,u,f,p.symm⟩
    have j : Hit r b := ⟨k,v,g,q.symm⟩
    rcases lt_trichotomy a b with t|t|t
    · exact ⟨b,rule.mpr ⟨j,a,t,i⟩⟩
    · subst b
      exact (w (p.trans q.symm)).elim
    exact ⟨a,rule.mpr ⟨i,b,t,j⟩⟩
  rintro ⟨m,d⟩
  obtain ⟨⟨l,u,f,a⟩,n,t,_,v,g,b⟩ := rule.mp d
  exact ⟨u,v,f,g,fun e => t.not_ge (l _ ((a.trans e).trans b.symm))⟩

theorem Merge.fails (h : Merge r) : ¬JoinAt r := by
  obtain ⟨u,v,f,g,k⟩ := h
  intro l
  obtain ⟨t,a,b⟩ := l _ _ f g
  exact k ((subpath (by have := f.lt;omega) a).trans
    (subpath (by have := g.lt;omega) b).symm)

end Xinghan.Absorb

