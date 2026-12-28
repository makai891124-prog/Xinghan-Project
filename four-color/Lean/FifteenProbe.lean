import FifteenExchange

/-!
一对最优实现。在两条固定边上取值不同，在其余边上逐项相同。
共同的双点可一起迁移。若抵达的顶点只见到两条差异边中的一条，就发生矛盾。
-/

namespace Xinghan.Marked
variable {E : Type} [DecidableEq E] {fs : List (Star E)}
  {x y u f g : E} {d t : E → P} {L : Nat}

def Probe (fs : List (Star E)) (L : Nat) (f g x : E) :=
  x ≠ f ∧ x ≠ g ∧ ∃ d t, Low fs L d ∧ Low fs L t ∧ d x = .b ∧ t x = .b ∧
    d f ≠ t f ∧ d g ≠ t g ∧ ∀ e, e ≠ f → e ≠ g → d e = t e

theorem Probe.symm (h : Probe fs L f g x) : Probe fs L g f x := by
  obtain ⟨a,b,d,t,i,j,k,l,r,s,u⟩ := h
  exact ⟨b,a,d,t,i,j,k,l,s,r,fun e p q => u e q p⟩

theorem Site.start (p : Site fs x y u) (h : Low fs L d) (a : d x = .b) :
    Probe fs L y u x := by
  refine ⟨p.1,Ne.symm p.rot.rot.1,?_⟩
  rcases p.guard h a with ⟨b,c⟩|⟨b,c⟩
  · obtain ⟨t,r,e,i,j,k⟩ := p.permute h a b c
    exact ⟨d,t,h,r,a,e,by rw [b,i]; decide,by rw [c,j]; decide,k⟩
  obtain ⟨t,r,e,i,j,k⟩ := p.flip.permute h a c b
  exact ⟨d,t,h,r,a,e,by rw [b,j]; decide,by rw [c,i]; decide,fun z m n => k z n m⟩

theorem Site.relocate (p : Site fs x y u) (h : Low fs L d) (a : d x = .b) :
    Probe fs L u x y := by
  let r := .b + -d y
  have k := p.transport h (p.rainbow h a) r
  apply p.rot.start k
  rw [p.second]
  unfold r
  rw [addp P.b,← assocp,pn,pz]

theorem Probe.agree (w : Probe fs L f g x) (p : Site fs x y u)
    (b : u ≠ f) (c : u ≠ g) : y ≠ f ∧ y ≠ g := by
  obtain ⟨_,_,d,t,i,j,k,l,r,s,m⟩ := w
  have a := m u b c
  have t' : d y = t y := by
    rcases p.guard i k with ⟨k₁,k₂⟩|⟨k₁,k₂⟩ <;>
      rcases p.guard j l with ⟨l₁,l₂⟩|⟨l₁,l₂⟩ <;> grind only
  exact ⟨fun e => r (e ▸ t'),fun e => s (e ▸ t')⟩

theorem Probe.carry (w : Probe fs L f g x) (p : Site fs x y u)
    (b : u ≠ f) (c : u ≠ g) : Probe fs L f g y := by
  obtain ⟨af,ag⟩ := w.agree p b c
  obtain ⟨xf,xg,d,t,i,j,k,l,r,s,m⟩ := w
  let sh := P.b + -d y
  have w₁ := p.transport i (p.rainbow i k) sh
  have w₂ := p.transport j (p.rainbow j l) sh
  have eq : d y + sh = .b := by unfold sh; rw [addp P.b,← assocp,pn,pz]
  refine ⟨af,ag,_,_,w₁,w₂,by rw [p.second,eq],by rw [p.second,← m y af ag,eq],?_,?_,?_⟩
  · rw [diag_away _ _ (Ne.symm xf) (Ne.symm af) (Ne.symm b),
        diag_away _ _ (Ne.symm xf) (Ne.symm af) (Ne.symm b)]
    exact r
  · rw [diag_away _ _ (Ne.symm xg) (Ne.symm ag) (Ne.symm c),
        diag_away _ _ (Ne.symm xg) (Ne.symm ag) (Ne.symm c)]
    exact s
  intro e a o
  by_cases ex : e = x
  · subst e; rw [p.first,p.first,k,l]
  by_cases ey : e = y
  · subst e; rw [p.second,p.second,m _ a o]
  by_cases eu : e = u
  · subst e; rw [p.third,p.third,m _ a o]
  rw [diag_away _ _ ex ey eu,diag_away _ _ ex ey eu,m _ a o]

theorem Probe.meet (w : Probe fs L f g x) (p : Site fs x y u) :
    (y = f ∧ u = g) ∨ (y = g ∧ u = f) ∨ (Probe fs L f g y ∧ Probe fs L f g u) := by
  by_cases a : u = f
  · have t : y = g := by
      apply Classical.byContradiction
      intro b
      exact (w.agree p.flip (fun e => p.rot.1 (e.trans a.symm)) b).1 a
    exact .inr (.inl ⟨t,a⟩)
  by_cases b : u = g
  · have t : y = f := by
      apply Classical.byContradiction
      intro c
      exact (w.agree p.flip c (fun e => p.rot.1 (e.trans b.symm))).2 b
    exact .inl ⟨t,b⟩
  have h := w.agree p a b
  exact .inr (.inr ⟨w.carry p a b,w.carry p.flip h.1 h.2⟩)

end Xinghan.Marked
