import FifteenPortsEqual

/-!
两个精确档位与最少性。若能分两岸，恰需 n/2 个转向并无条件得到非零标记。否则恰需 n/2−1 个转向，非零仍然等价于可着色。最少性针对全部满足齐次方程的变化。
-/
namespace Xinghan.Marked.Ports

open Q
variable {E : Type} {f : List (Star E)} {s : List E} {x y d c : E → P}
variable {a b e : E} {l r : List (Pair E)} {g : Pair E} {i j : P}
variable {v w : Star E} {A B : List (Star E)}
variable {L R : List (Form E)} {h : Form E}
variable {W : List (E → P)} {r₁ r₂ : Form E}

variable [DecidableEq E]

theorem needed (p : Paired f) (c : Joined f) (a : e∈edges f)
    (j : Tracks f B (f.map total)) :
    f.length ≤ 2*B.length + 2 := by
  have q : Certifies f f := fun _ h => h
  have t := at_least c a q j
  have w := twice p
  omega

theorem all_needed (p : Paired f) (c : Joined f) (a : e∈edges f)
    (j : Tracks f B (f.map total)) (u : Banks f) :
    f.length ≤ 2*B.length := by
  have t : f≠[] := by intro h; simp [h,edges] at a
  obtain ⟨T,l,b⟩ := save_one u t
  have k := at_least c a b j
  have w := twice p
  omega

theorem exact_two (p : Paired f) (c : Joined f) (a : e∈edges f) :
    (Banks f ∧ 2*(listens f).length=f.length ∧ score f (draw f)=1) ∨
    (¬Banks f ∧ 2*(listens f).length+2=f.length) := by
  rcases split_width p a c with b|b
  · exact .inl ⟨b,Nat.le_antisymm (width p c a) (all_needed p c a (all_seen f) b),
      bank_success a c b⟩
  · refine .inr ⟨?_,Nat.le_antisymm b (needed p c a (all_seen f))⟩
    intro t
    have h := all_needed p c a (all_seen f) t
    omega

theorem minimum (p : Paired f) (c : Joined f) (a : e∈edges f)
    (j : Tracks f B (f.map total)) : (listens f).length≤B.length := by
  rcases exact_two p c a with ⟨r,k,_⟩|⟨_,k⟩
  · have w := all_needed p c a j r
    omega
  · have w := needed p c a j
    omega

theorem high_iff (p : Paired f) (c : Joined f) (a : e∈edges f) :
    2*(listens f).length=f.length ↔ Banks f := by
  rcases exact_two p c a with ⟨r,k,_⟩|⟨r,k⟩
  · exact ⟨fun _ => r,fun _ => k⟩
  · exact ⟨fun z => by omega,fun z => (r z).elim⟩

theorem two_budgets (p : Paired f) (c : Joined f) (a : e∈edges f) :
    (Banks f ∧ score f (draw f)=1 ∧ mass (names f) (draw f)≤3*((f.length+5)/6)) ∨
    (¬Banks f ∧ (score f (draw f)=1 ↔ ∃ x,Proper f x) ∧
      mass (names f) (draw f)≤3*((f.length+3)/6)) := by
  have m := half_price p c a
  rcases exact_two p c a with ⟨r,_,h⟩|⟨r,k⟩
  · exact .inl ⟨r,h,m.2⟩
  · have t := (draw_rule a c).2
    exact .inr ⟨r,m.1,by omega⟩

theorem binary_budget (p : Paired f) (c : Joined f) (a : e∈edges f)
    (t : NoLoop f) (b : NoBridge f) (u : NoTheta f) (x : E → P) (g : Proper f x) :
    ∃ d, Cheapest f d ∧ Thin (names f) d ∧
      mass (names f) d ≤ 3*(((listens f).length+2)/3) := by
  obtain ⟨r,j⟩ := draw_rule a c
  have w := r.mpr ⟨x,g⟩
  rw [check_eq] at w
  have z : score f (draw f)≠0 := by rw [w]; exact one_nz
  obtain ⟨d,h,o,_⟩ := cheapest_thin t p b u z
  exact ⟨d,h,o,Nat.le_trans (h.2 _ z) j⟩

end Xinghan.Marked.Ports
