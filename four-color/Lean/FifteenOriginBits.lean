import FifteenCompassPlanes

/-!
整数方格的四种奇偶组合恰好给出四元素域的四个标签。是否换号是一个二次形式。沿闭路求和后与行列式给出的积相同。
-/
namespace Xinghan.Marked.Moving

open Exchange Compass DASMobius

variable {S : Type} {A : S → S → Prop} {i j : S}
variable {n : Nat} {w v : S → S → Bool} {b : Bool} {p : Fin n → S}

def decode : Bool → Bool → Q
  | false,false => 0
  | true,false => 1
  | false,true => .exp .a
  | true,true => .exp .b

theorem bits_read (x y : Bool) : bits (decode x y) = (x,y) := by
  cases x <;> cases y <;> rfl

theorem recover (q : Q) : decode (bits q).1 (bits q).2 = q := by
  apply bits_inj
  rw [bits_read]

def nz (q : Q) := decide (q ≠ 0)

def apart (c : S → Q) (i j : S) := nz (c i+c j)

theorem apart_def (c : S → Q) (i j : S) :
    apart c i j = decide (c i ≠ c j) := by
  simp [apart,nz,add_eq_dark]

theorem apart_alt (c : S → Q) : Alt (apart c) := by
  constructor
  · intro i; simp [apart_def]
  intro i j; simp only [apart_def,ne_comm]

def lobe (c : S → Q) :=
  pair (fun i => (bits (c i)).1) (fun i => (bits (c i)).2)

theorem lobe_alt (c : S → Q) : Alt (lobe c) :=
  ⟨pair_diag _ _,pair_symm _ _⟩

theorem law (a b : Q) :
    (nz a ^^ ((bits a).1 && (bits b).2 ^^ ((bits b).1 && (bits a).2)) ^^ nz b)
     = nz (a + b) := by
  rcases a with _|(_|_|_) <;> rcases b with _|(_|_|_) <;> rfl

theorem polar (c : S → Q) : reframe (fun i => nz (c i)) (lobe c) = apart c := by
  funext i j
  exact law _ _

theorem circuit_eq (c : S → Q) (h : 0 < n) (p : Fin n → S) :
    holonomy (circuit h p (lobe c)) = holonomy (circuit h p (apart c)) :=
  all_tours (s := List.ofFn p) (w := lobe c) (v := apart c)
    ⟨fun i => nz (c i),fun i _ j _ => congrFun (congrFun (polar c) i) j⟩
    n h p (fun i => List.mem_ofFn.mpr ⟨i,rfl⟩)

end Xinghan.Marked.Moving
