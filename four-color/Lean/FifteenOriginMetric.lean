import FifteenOriginGauge

/-!
边的长度平方只需取模四。它为四的倍数恰好等价于两端奇偶标签相同。因此任意闭路的二倍有向面积奇偶可以仅凭各段的长平方余数读出。
-/
namespace Xinghan.Marked.Moving

open Exchange Compass DASMobius

variable {S : Type} {A : S → S → Prop} {i j : S}
variable {n : Nat} {w v : S → S → Bool} {b : Bool} {p : Fin n → S}

def lengthSq (x y : S → Int) (i j : S) :=
  (x i-x j)*(x i-x j)+(y i-y j)*(y i-y j)

theorem square_bit (x : Int) : x*x%4 = x%2 := by
  have q : x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 := by omega
  rw [Int.mul_emod]
  rcases q with e|e|e|e <;> rw [e] <;> omega

theorem metric_pair (x y : S → Int) (i j : S) :
    lengthSq x y i j % 4 = 0 ↔ parityLabel x y i = parityLabel x y j := by
  rw [lengthSq,Int.add_emod,square_bit,square_bit]
  have u (a b c d : Bool) : decode a b = decode c d ↔ a=c ∧ b=d := by
    constructor
    · intro m
      have z := congrArg bits m
      rw [bits_read,bits_read,Prod.mk.injEq] at z
      exact z
    rintro ⟨rfl,rfl⟩
    rfl
  simp only [parityLabel,u,low,decide_eq_decide]
  omega

def byLength (t : Fin n → Int) : Z2Bundle n :=
  fun i => spin (decide (t i % 4 ≠ 0))

def Accurate (h : 0 < n) (p : Fin n → S) (x y : S → Int) (t : Fin n → Int) :=
  ∀ i, t i % 4 = lengthSq x y (p i) (p (Compass.step h i)) % 4

theorem length_read (h : 0 < n) (p : Fin n → S) (x y : S → Int)
    {t : Fin n → Int} (m : Accurate h p x y t) :
    byLength t = circuit h p (apart (parityLabel x y)) := by
  funext i
  rw [byLength,circuit,apart_def,m]
  simp only [ne_eq,metric_pair]

theorem length_area (h : 0 < n) (p : Fin n → S) (x y : S → Int)
    {t : Fin n → Int} (m : Accurate h p x y t) :
    holonomy (byLength t) = spin (low (twiceArea h p x y)) := by
  rw [length_read h p x y m,← circuit_eq,parity_pair,shoelace]

end Xinghan.Marked.Moving
