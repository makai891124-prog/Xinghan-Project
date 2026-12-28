import FifteenEchoEdge

/-!
在一个顶点附近，把剩余次数 d+2 的所有实点读法一起考虑。
若一个端口付不出一颗点，则另外两个端口的一点读数相同，且都付不出两颗。
若一个端口能付出两颗，则一定另有一个也能支付两颗，第三个至少能支付一颗。
-/

namespace Xinghan.Marked
open Q

variable {n d : Nat} {w x y z : Points n → Q}

def quiet (w x : Points n → Q) (d : Nat) :=
  ∀ f, Pay n d f → response (tagged w x) f = 0

def twinDot (x : Points n → Q) := fun p => x p * x p

def threeLive (w x y z : Points n → Q) :=
  ∀ p, w p ≠ 0 → x p ≠ 0 ∧ y p ≠ 0 ∧ z p ≠ 0 ∧ x p + y p = z p

theorem three_roll (a : threeLive w x y z) : threeLive w y z x := by
  intro p h
  obtain ⟨u,v,r,g⟩ := a p h
  refine ⟨v,r,u,?_⟩
  rw [← g,plusQ (x p),← assocQ,doubleQ,zero_add]

theorem twin_relation (a : threeLive w x y z) :
    tagged w (twinDot z) = tagged w (fun p => x p * y p) := by
  funext p
  by_cases h : w p = 0
  · simp only [tagged,h,zero_mul]
  obtain ⟨u,v,r,g⟩ := a p h
  have k (i j : Q) : i ≠ 0 → j ≠ 0 → i+j ≠ 0 → (i+j)*(i+j) = i*j := by
    rcases i with _|(_|_|_) <;> rcases j with _|(_|_|_) <;> decide
  rw [← g] at r
  simp only [tagged,twinDot,← g,k _ _ u v r]

theorem twin_response (a : threeLive w x y z) (f : Points n → Q) :
    response (tagged w (twinDot z)) f = response (tagged w x) (fun p => y p * f p) := by
  rw [twin_relation a]
  simp only [response,tagged,massoc]

theorem quiet_cost (a : threeLive w x y z) (g : Pay n 1 y) (q : quiet w x (d+1)) :
    quiet w (twinDot z) d := by
  intro f p
  rw [twin_response a]
  exact q _ (by simpa only [Nat.add_comm 1] using pay_product g p)

theorem port_linear (a : threeLive w x y z) (f : Points n → Q) :
    response (tagged w x) f + response (tagged w y) f = response (tagged w z) f := by
  have u (p : Points n) : w p * x p + w p * y p = w p * z p := by
    by_cases h : w p = 0
    · simp only [h,zero_mul,zero_add]
    rw [← splash,(a p h).2.2.2]
  simp only [response,tagged,← echo_add,← collect_add,← spread,u]

theorem port_square (a : threeLive w x y z) : threeLive w (twinDot x) (twinDot y) (twinDot z) := by
  intro p h
  obtain ⟨u,v,r,b⟩ := a p h
  have sq (i : Q) : i ≠ 0 → i*i ≠ 0 := by rcases i with _|(_|_|_) <;> decide
  exact ⟨sq _ u,sq _ v,sq _ r,by simp only [twinDot,← square_add,b]⟩

theorem port_quiet (a : threeLive w x y z) (h : quiet w x d) : quiet w y d ↔ quiet w z d := by
  have u (f : Points n → Q) (p : Pay n d f) :
      response (tagged w y) f = response (tagged w z) f := by
    have q := port_linear a f
    rwa [h f p,zero_add] at q
  exact ⟨fun g f p => (u f p).symm.trans (g f p),fun g f p => (u f p).trans (g f p)⟩

theorem quiet_square (p : Pay n 1 x) (u : quiet w x (d+1)) :
    quiet w (twinDot x) d := by
  intro f g
  have h := u (fun i => x i * f i) (by simpa only [Nat.add_comm 1] using pay_product p g)
  simpa only [response,tagged,twinDot,massoc] using h

theorem hidden_port (a : threeLive w x y z) (p : Pay n 1 x) (g : Pay n 1 y) (q : quiet w x (d+1)) :
    (quiet w y (d+1) ↔ quiet w z (d+1)) ∧ quiet w (twinDot y) d ∧ quiet w (twinDot z) d := by
  have r := quiet_cost a g q
  have b := quiet_square p q
  exact ⟨port_quiet a q,(port_quiet (port_square a) b).mpr r,r⟩

theorem high_port (a : threeLive w x y z) (p : Pay n 1 x) (u : Pay n 1 z)
    (hi : ¬ quiet w (twinDot x) d) :
    ¬ quiet w x (d+1) ∧ ¬ quiet w y (d+1) ∧ ¬ quiet w z (d+1) ∧
      (¬ quiet w (twinDot y) d ∨ ¬ quiet w (twinDot z) d) := by
  have b := three_roll a
  have c := three_roll b
  refine ⟨fun h => hi (quiet_square p h),fun h => hi (quiet_cost b u h),
          fun h => hi (hidden_port c u p h).2.1,?_⟩
  by_cases h : quiet w (twinDot y) d
  · exact .inr (fun f => hi ((port_quiet (port_square b) h).mp f))
  exact .inl h

end Xinghan.Marked
