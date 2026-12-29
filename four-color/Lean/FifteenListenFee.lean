import FifteenListenOptimal

/-!
逐题重新计费，每题只计后来加的圆点。由总余数推出费用的模三约束，零点题和单点题可直接还原。
-/
namespace Xinghan.Marked.Listen

open Q Triple Triple.Mode Diamond

variable {c d b : Nat → P} {i j k r : P}
variable {x y : State}
open DASFoundations

variable {u : Probe}

def allWires : List Nat := [0,1,2] ++ inner
def assign (u : Probe) := joinDots ports inner [] u.inside bare u.cap3
def fee (u : Probe) := mass inner u.inside + Triple.cost u.cap3
def paid (ts : List Probe) := (ts.map fee).sum

theorem charge_fee (u : Probe) : fee u % 3 = dots (-(focus u)) := by
  have e : Triple.cost u.cap3 % 3 = dots (-bucket u.cap3) := by
    rcases u.cap3 with ⟨i,j,k⟩
    cases i <;> cases j <;> cases k <;> rfl
  rw [fee,Nat.add_mod,e,mass_mod,focus]
  change (dots (charge inner u.inside)+dots (-bucket u.cap3))%3=
    dots (-(bucket u.cap3 + -(charge inner u.inside)))
  cases charge inner u.inside <;> cases bucket u.cap3 <;> rfl

theorem fee_as_mass (u : Probe) : fee u = mass allWires (assign u) := by
  have h := (cap concrete).left_agrees u.cap3 u.inside bare
  have g := (cap concrete).actual_face u.cap3 u.inside bare
  change face ports (assign u)=u.cap3 at g
  change _=dots (assign u 0)+(dots (assign u 1)+(dots (assign u 2)+mass inner (assign u)))
  rw [same_cost (show ∀ x ∈ inner, assign u x=u.inside x from h)]
  conv => lhs; rw [fee,← g]
  change mass inner u.inside + (dots (assign u 0) + (dots (assign u 1)+dots (assign u 2)))=_
  omega

theorem zeros {s : List Nat} (h : mass s d=0) : ∀ i ∈ s, d i=P.z := by
  induction s with
  | nil => simp
  | cons i s ih =>
    intro e m
    rw [mass] at h
    rcases List.mem_cons.mp m with rfl|l
    · cases k : d e <;> simp [k,dots] at h ⊢
    exact ih (by omega) e l

theorem single {s : List Nat} (a : s.Nodup) (h : mass s d=1) :
    ∃ i ∈ s, ∀ e ∈ s,d e=tick i e := by
  induction s with
  | nil => cases h
  | cons i s ih =>
    obtain ⟨n,l⟩ := List.nodup_cons.mp a
    rw [mass] at h
    cases q : d i with
    | z =>
      rw [q,dots] at h
      obtain ⟨j,m,t⟩ := ih l (by omega)
      refine ⟨j,List.mem_cons_of_mem _ m,?_⟩
      intro e w
      rcases List.mem_cons.mp w with rfl|v
      · have f : e≠j := fun g => n (g.symm ▸ m)
        simp [q,tick,f]
      exact t _ v
    | a =>
      rw [q,dots] at h
      refine ⟨i,List.mem_cons_self,?_⟩
      intro e w
      rcases List.mem_cons.mp w with rfl|v
      · simp [q,tick]
      have f : e≠i := fun g => n (g ▸ v)
      rw [zeros (show mass s d=0 by omega) _ v]
      simp [tick,f]
    | b => simp [q,dots] at h; omega

end Xinghan.Marked.Listen
