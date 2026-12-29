import FifteenListenFour

/-!
把参考输入下的内部求和精确地展开为四个非零域元。每个域元只需一个三进制指数，继续加点时这些指数分别相加。
-/
namespace Xinghan.Marked.Listen

open Q Triple Triple.Mode Diamond

variable {c d b : Nat → P} {i j k r : P}

def base := paint3 .a .z .z
def red := paint3 .b .z .z
def jade := paint3 .a .b .z
def blue := paint3 .a .z .a

def combine (f : (Nat → P) → Q) := f base + (f red + (f jade + f blue))

theorem expand (c : Nat → P) :
    test web (reference c) = combine (fun u => spike inner u c) := by
  change test web (reference c) = one c .a .z .z + (one c .b .z .z +
    (one c .a .b .z + one c .a .z .a))
  by_cases p : fits3 c
  · rw [test_ok _ _ p,pick p,pick p,pick p,pick p]
    rcases only_four p with ⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩ <;> simp [u,v,w]
  rw [test_bad _ _ p,miss p (i:=.a) (j:=.z) (k:=.z) (by simp [Four]),
    miss p (i:=.b) (j:=.z) (k:=.z) (by simp [Four]),
    miss p (i:=.a) (j:=.b) (k:=.z) (by simp [Four]),
    miss p (i:=.a) (j:=.z) (k:=.a) (by simp [Four])]
  rfl

def hear (d : Nat → P) := sample inner web ports d
def sealed (d : Nat → P) := summary inner web ports d

theorem summed (d : Nat → P) : hear d = combine (weight inner d) := by
  have eq : (fun u => test web (reference u)) =
      fun u => combine (fun b => spike inner b u) := funext expand
  change read inner (fun u => test web (reference u)) d = _
  rw [eq]
  simp only [combine,read_add,hit_weight concrete.nodup]

def key (d : Nat → P) (u : Nat → P) := unpack (weight inner d u)

theorem actual_key (d u : Nat → P) : exp (key d u) = weight inner d u := by
  unfold key
  apply exp_unpack
  have nz (s : List Nat) : weight s d u ≠ 0 := by
    induction s with
    | nil => exact one_nz
    | cons e l ih =>
      rw [weight,← exp_unpack ih,← exp_add]
      exact exp_nz _
  exact nz _

def add (d b : Nat → P) := fun e => d e + b e

theorem additive (d b u : Nat → P) : key (add d b) u = key d u + key b u := by
  apply Q.exp.inj
  rw [actual_key,exp_add,actual_key,actual_key]
  exact weight_join inner d b u

end Xinghan.Marked.Listen
