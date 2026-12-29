import FifteenPortsBudget
import FifteenBipartite

/-!
若一个线性条件由三边之和决定，就能逐个剥离顶点。模三的非零系数只有正一、负一，恰可记为两堆。
-/
namespace Xinghan.Marked.Ports

open Q
variable {E : Type} {f : List (Star E)} {s : List E} {x y d c : E → P}
variable {a b e : E} {l r : List (Pair E)} {g : Pair E} {i j : P}
variable {v w : Star E} {A B : List (Star E)}
variable {L R : List (Form E)} {h : Form E}
variable {W : List (E → P)} {r₁ r₂ : Form E}

def lump (A : List (Star E)) (x : E → P) := charge (edges A) x

theorem lump_cons (v : Star E) (A : List (Star E)) (x : E → P) :
    lump (v::A) x=total v x + lump A x := by
  unfold lump
  rw [show edges (v::A)=edges [v]++edges A from rfl,charge_append]
  simp [edges,charge,total,assocp]

def Dependent (r : Form E) (A : List (Star E)) :=
  ∀ x,silent (A.map total) x → r x=.z

theorem lin_plus (a : Linear r₁) (b : Linear r₂) :
    Linear (fun x => r₁ x + r₂ x) := by
  intro x y i
  change r₁ (mix x y i) + r₂ (mix x y i)=_
  rw [a,b,twist (r₁ x),distpr]

theorem lin_minus (a : Linear r₁) : Linear (fun x => -r₁ x) := by
  intro x y i
  change -r₁ (mix x y i)=_
  rw [a,invp]
  dsimp only
  cases i <;> cases r₁ y <;> rfl

theorem dep_step (p : Linear h) (t : Dependent h (v::A)) :
    Dependent h A ∨ Dependent (fun x => h x + total v x) A ∨
      Dependent (fun x => h x + -total v x) A := by
  by_cases b : Dependent h A
  · exact .inl b
  have g : ∃ y,silent (A.map total) y ∧ h y ≠.z := by
    apply Classical.byContradiction
    exact fun u => b (fun x w => Classical.byContradiction (fun z => u ⟨x,w,z⟩))
  obtain ⟨y,a,r⟩ := g
  have w (x : E → P) (o : silent (A.map total) x) (z : total v x=.z) : h x=.z := by
    apply t
    intro u m
    rcases List.mem_cons.mp m with rfl|d
    · exact z
    · exact o _ d
  have byv : total v y≠.z := fun d => r (w _ a d)
  have u (x : E → P) (i : silent (A.map total) x) :
      h x + (-total v x * total v y) * h y = .z := by
    rw [← p]
    apply w _ _ (squash_zero (linear_total v) byv x)
    intro z j
    obtain ⟨l,m,rfl⟩ := List.mem_map.mp j
    have e : total l ∈ A.map total := List.mem_map_of_mem m
    rw [squash,linear_total,i _ e,a _ e,timesz,zp]
  have d : (∀ k : P,-k*total v y*h y=k) ∨ (∀ k : P,-k*total v y*h y= -k) := by
    revert byv r
    cases total v y <;> cases h y <;> intro u v <;> first | contradiction | (left; intro k; cases k <;> rfl) | (right; intro k; cases k <;> rfl)
  right
  rcases d with d|d
  · exact Or.inl (fun x a => by simpa only [d] using u x a)
  · exact Or.inr (fun x a => by simpa only [d] using u x a)

end Xinghan.Marked.Ports
