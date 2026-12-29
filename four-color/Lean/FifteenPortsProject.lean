import FifteenPortsColumns

/-!
取一个新条件 h，从保留的列中任选一列 y 使 h(y) 非零。每列都减掉恰当倍数的 y，令 h 消失。已满足条件的变化保持不变。
-/
namespace Xinghan.Marked.Ports

open Q
variable {E : Type} {f : List (Star E)} {s : List E} {x y d c : E → P}
variable {a b e : E} {l r : List (Pair E)} {g : Pair E} {i j : P}
variable {v w : Star E} {A B : List (Star E)}
variable {L R : List (Form E)} {h : Form E}
variable {W : List (E → P)} {r₁ r₂ : Form E}

theorem scale_add (i j k p : P) :
    -((i+j*k)) * p = -i*p + j*(-k*p) := by
  have u : -(j*k) * p = j*(-k*p) := by cases j <;> cases k <;> cases p <;> rfl
  rw [invp,distp,u]

def squash (h : Form E) (y x : E → P) := mix x y (-h x*h y)

theorem squash_zero (l : Linear h) (q : h y≠.z) (x : E → P) :
    h (squash h y x)=.z := by
  rw [squash,l]
  revert q
  cases h y <;> cases h x <;> decide

theorem squash_fixed (y : E → P) (q : h x=.z) : squash h y x=x := by
  funext a
  simp only [squash,mix,q,show -P.z=P.z from rfl,ztimes,zp]

theorem move_form (a : Linear h) (b : Linear r₁) (y : E → P) :
    Linear (fun x => r₁ (squash h y x)) := by
  intro x z i
  unfold Linear at a b
  simp only [squash,b,a,scale_add,distp]
  have w (u v w : P) : u*v*w=u*(v*w) := by cases u <;> cases v <;> cases w <;> rfl
  rw [twist (r₁ x),distpr, w i]

theorem move_support (a : Supported s h) (b : Supported s r₁) (y : E → P) :
    Supported s (fun x => r₁ (squash h y x)) := by
  intro x z m
  apply b
  intro u t
  rw [squash,squash,mix,mix,a _ _ m,m _ t]

theorem squash_pool (p : Pool s L W) (a : Linear h) (b : Supported s h)
    (q : y∈W) (t : h y≠.z) (m : ∀ r∈L,Linear r) :
    Pool s (h::L) (W.map (squash h y)) := by
  constructor
  · intro w u
    obtain ⟨x,k,rfl⟩ := List.mem_map.mp u
    intro r l
    rcases List.mem_cons.mp l with rfl|l
    · exact squash_zero a t _
    · rw [squash,m _ l,p.1 x k _ l,p.1 y q _ l,timesz,zp]
  · intro r c d g x l
    have w := p.2 _ (move_form a c y) (move_support b d y)
      (fun i u => g _ (List.mem_map_of_mem u)) x (fun i z => l i (List.mem_cons_of_mem _ z))
    change r (squash h y x)=.z at w
    rwa [squash_fixed y (l _ List.mem_cons_self)] at w

end Xinghan.Marked.Ports
