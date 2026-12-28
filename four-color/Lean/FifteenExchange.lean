import FifteenEnergy

/-!
最优标记中双点边两侧都必须是 0、1、2 的排列。若三条边恰好为 2、1、0，
把它们全部清零会降低代价，因此清零后的读数必为零。三项关系于是允许
只交换 0、1 而保持读数非零。这个交换不来自单份着色上的乘积恒等式。
-/

namespace Xinghan.Marked

variable {E : Type} [DecidableEq E] {x y u : E} {fs : List (Star E)}
  {d t : E → P} {L : Nat}

theorem Site.pay (p : Site fs x y u) (h : Low fs L d) (i : P) :
    cost L (d x) + cost L (d y) + cost L (d u) ≤
      cost L (d x + i) + cost L (d y + i) + cost L (d u + i) := by
  have a := h.2 (diag (x,y,u) i d) (by rw [p.steady]; exact h.1)
  have b := p.diag_energy L d i
  omega

theorem force_two (L : Nat) (j k : P)
    (p : cost L .b + cost L j + cost L k ≤
          cost L (P.b+.a) + cost L (j+.a) + cost L (k+.a))
    (q : cost L .b + cost L j + cost L k ≤
          cost L (P.b+.b) + cost L (j+.b) + cost L (k+.b)) :
    (j = .a ∧ k = .z) ∨ (j = .z ∧ k = .a) := by
  cases j <;> cases k <;>
    simp only [show P.b+P.b = .a from rfl,show P.b+P.a = .z from rfl,
      show P.a+P.b = .z from rfl,show P.a+P.a = .b from rfl,pz,cost] at p q <;>
    first | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨rfl,rfl⟩ | omega

theorem Site.guard (p : Site fs x y u) (h : Low fs L d) (a : d x = .b) :
    (d y = .a ∧ d u = .z) ∨ (d y = .z ∧ d u = .a) := by
  have j := p.pay h .a
  have k := p.pay h .b
  rw [a] at j k
  exact force_two L _ _ j k

theorem Site.rainbow (p : Site fs x y u) (h : Low fs L d) (a : d x = .b) :
    distinct (d x) (d y) (d u) := by
  rcases p.guard h a with ⟨b,c⟩|⟨b,c⟩ <;> rw [a,b,c] <;> unfold distinct <;> decide

theorem shift_cost (L : Nat) (i j k r : P) (h : distinct i j k) :
    cost L i + cost L j + cost L k = cost L (i+r) + cost L (j+r) + cost L (k+r) := by
  have all (w : P) : cost L (.z + w) + cost L (.a + w) + cost L (.b + w) =
      cost L .z + cost L .a + cost L .b := by
    cases w <;> simp only [show P.b+P.b = .a from rfl,show P.b+P.a = .z from rfl,
      show P.a+P.b = .z from rfl,show P.a+P.a = .b from rfl,pz,zp] <;> omega
  have t := all r
  unfold distinct at h
  cases i <;> cases j <;> cases k <;> simp at h <;> omega

theorem Site.transport (p : Site fs x y u) (h : Low fs L d)
    (a : distinct (d x) (d y) (d u)) (i : P) : Low fs L (diag (x,y,u) i d) := by
  apply h.move
  · rw [p.steady]
    exact h.1
  have t := p.diag_energy L d i
  rw [shift_cost L _ _ _ i a] at t
  omega

theorem Site.first (p : Site fs x y u) (d : E → P) (i : P) :
    diag (x,y,u) i d x = d x + i := by
  simp only [diag,bump_off (Ne.symm p.rot.rot.1),bump_off p.1,bump_at]

theorem Site.second (p : Site fs x y u) (d : E → P) (i : P) :
    diag (x,y,u) i d y = d y + i := by
  simp only [diag,bump_off p.rot.1,bump_off (Ne.symm p.1),bump_at]

theorem Site.third (p : Site fs x y u) (d : E → P) (i : P) :
    diag (x,y,u) i d u = d u + i := by
  simp only [diag,bump_off p.rot.rot.1,bump_off (Ne.symm p.rot.1),bump_at]

theorem diag_away (d : E → P) (i : P) {e : E} (a : e ≠ x) (b : e ≠ y) (c : e ≠ u) :
    diag (x,y,u) i d e = d e := by simp only [diag,bump_off a,bump_off b,bump_off c]

theorem tilt_away (d : E → P) (i : P) {e : E} (a : e ≠ x) (b : e ≠ y) :
    tilt (x,y,u) i d e = d e := by simp only [tilt,bump_off a,bump_off b]

theorem Site.permute (p : Site fs x y u) (h : Low fs L d)
    (a : d x = .b) (b : d y = .a) (c : d u = .z) :
    ∃ t, Low fs L t ∧ t x = .b ∧ t y = .z ∧ t u = .a ∧
      ∀ e, e ≠ y → e ≠ u → d e = t e := by
  have no : score fs (tilt (x,y,u) .a d) = 0 := by
    apply Classical.byContradiction
    intro nz
    have m := h.2 _ nz
    have q := p.tilt_energy L d .a
    rw [a,b,show P.b + .a = .z from rfl,pn,cost,cost,cost] at q
    omega
  let f := tilt (x,y,u) .b d
  have f_low : Low fs L f := by
    apply h.move
    · have r := p.split d
      rw [no,zero_add] at r
      exact r ▸ h.1
    have q := p.tilt_energy L d .b
    rw [a,b,show P.b + .b = .a from rfl,show P.a + -P.b = .b from rfl] at q
    unfold f
    omega
  have ax : f x = .a := by simp only [f,tilt,bump_off p.1,bump_at,a]; rfl
  have ay : f y = .b := by simp only [f,tilt,bump_off (Ne.symm p.1),bump_at,b]; rfl
  have au : f u = .z := (tilt_away _ _ p.rot.rot.1 (Ne.symm p.rot.1)).trans c
  have tri : distinct (f x) (f y) (f u) := by rw [ax,ay,au]; unfold distinct; decide
  have top : diag (x,y,u) .a f x = .b := by rw [p.first,ax]; rfl
  refine ⟨_,p.transport f_low tri .a,top,by rw [p.second,ay]; rfl,by rw [p.third,au]; rfl,?_⟩
  intro e ey eu
  by_cases ex : e = x
  · subst e; exact a.trans top.symm
  rw [diag_away _ _ ex ey eu,show f e = d e from tilt_away _ _ ex ey]

end Xinghan.Marked
