import FifteenCompassLattice

/-!
在同一圈把所有坐标同时平移，整数鞋带和不变，证明由端点差逐项抵消给出。把最短读数表中的多对坐标同时接回整数行列式。
-/
namespace Xinghan.Marked.Compass

open Exchange DASMobius DASFoundations

variable {S : Type} {s : List S} {r a b c i j : S} {n : Nat}
variable {w v g : S → S → Bool} {f d : S → Bool}

theorem move_det (x y : S → Int) (a b : Int) (i j : S) :
    det (fun u => x u + a) (fun u => y u + b) i j =
    det x y i j + (a*y j - x j*b) - (a*y i - x i*b) := by
  simp only [det,Int.add_mul,Int.mul_add]
  omega

theorem end_shift (n : Nat) (f g u : Nat → Int)
    (h : ∀ i, g i = f i + u (i+1) - u i) :
    plusInt n g = plusInt n f + u n - u 0 := by
  induction n with
  | zero => simp [plusInt]
  | succ k ih => rw [plusInt,plusInt,h k,ih]; omega

theorem closed_shift (h : 0 < n) (p : Fin n → S)
    (x y : S → Int) (a b : Int) :
    twiceArea h p (fun i => x i+a) (fun i => y i+b) = twiceArea h p x y := by
  let u := fun i => a*y (cyclic h p i) - x (cyclic h p i)*b
  have z : u n = u 0 := by simp [u,cyclic]
  rw [twiceArea,twiceArea,end_shift _ _ _ u (fun i => move_det x y a b
    (cyclic h p i) (cyclic h p (i+1))),z]
  omega

def onePlane (u v : S → Bool) (i j : S) := det (fun k => (encode (u k)).toNat)
  (fun k => (encode (v k)).toNat) i j

def signedSum : List (Layer S) → S → S → Int
  | [],_,_ => 0
  | (u,v)::l,i,j => onePlane u v i j + signedSum l i j

theorem extract (b : Bool) : low (encode b).toNat = b := by cases b <;> rfl

theorem binary_det (u v : S → Bool) (i j : S) :
    low (onePlane u v i j) = pair u v i j := by
  simp only [onePlane,det,low_sub,low_mul,extract,pair]

theorem read_sum (l : List (Layer S)) (i j : S) :
    low (signedSum l i j) = sum l i j := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨u,v⟩ := a
    rw [signedSum,sum,low_add,binary_det,ih]

end Xinghan.Marked.Compass
