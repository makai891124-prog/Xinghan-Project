import FifteenTranslate
import FifteenCapacity

/-!
一个自由量、剩余一次。只存三次回答就可以恢复任何相同代数扩张的读数。
下界针对任意四值权函数，甚至限制支撑只许落在 1、ω²。
这里不要求八份任意权值都由某张特定平面图实现。
-/

namespace Xinghan.Marked
open Q

abbrev Weight1 := Points 1 → Q

def codeDot (w : Weight1) : Trio :=
  ⟨decide (response w (fun _ => 1) = 1),
   decide (response w first16 = 1),decide (response w axis16 = 1)⟩

theorem field_traces (u v : Q)
    (h : decide (echo u = 1) = decide (echo v = 1))
    (k : decide (echo (exp .a*u) = 1) = decide (echo (exp .a*v) = 1)) : u = v := by
  revert h k
  rcases u with _|(_|_|_) <;> rcases v with _|(_|_|_) <;> decide

theorem pure_response (w : Weight1) (c : Q) :
    response w (fun _ => c) = echo (c * collectQ w) := by
  unfold response
  simp only [prodQ _ c,collect_scale]

theorem bit_response (v w : Weight1) (f : Weight1)
    (h : decide (response v f = 1) = decide (response w f = 1)) :
    response v f = response w f := by
  have a : Bit (response v f) := echo_bit _
  have b : Bit (response w f) := echo_bit _
  rcases a with a|a <;> rcases b with b|b <;> rw [a,b] at h ⊢ <;> first | rfl | contradiction

theorem axis_one : axis16 = nmul (mono16 1) := by
  funext p
  match p with
  | .cons t .nil => simp [nmul,mono16,axis16,raisedQ]

theorem code_linear {v w : Weight1} (e : codeDot v = codeDot w)
    {f : Weight1} (p : Pay 1 1 f) : response v f = response w f := by
  have lo := congrArg Trio.lo e
  have mid := congrArg Trio.mid e
  have hi := congrArg Trio.hi e
  simp only [codeDot,show first16 = (fun _ => exp .a) from rfl,pure_response,one_mul] at lo mid
  have a := field_traces _ _ lo mid
  induction p with
  | full s g =>
    have q : s = mono16 1 := by
      match s with
      | .cons i .nil =>
        simp only [wt,Nat.add_zero] at g
        rw [g]; rfl
    rw [q,← axis_one]
    exact bit_response v w axis16 hi
  | low s c g =>
    have u : s = blanks 1 := by
      match s with
      | .cons i .nil =>
        simp only [wt,Nat.add_zero] at g
        rw [show i = 0 by omega]; rfl
    simp only [u,blanks_at,mul1,pure_response,a]
  | add _ _ i j => rw [response_add,response_add,i,j]

theorem read_one_now {v w : Weight1} (e : sameFuture v w 1) {f : Weight1} (p : Pay 1 1 f) :
    response v f = response w f := by
  have h := e 0 [] [f] rfl (by simp) (by simpa using p)
  simpa only [List.nil_append,closeCups,show readDots [f] = f by funext x; rw [readDots,readDots,mul1]] using h

theorem code_complete (v w : Weight1) : codeDot v = codeDot w ↔ sameFuture v w 1 := by
  constructor
  · intro eq r s t k a b
    apply code_linear eq
    apply cups_pay
    rw [← k,← List.length_append]
    exact pay_inputs _ (fun i z => (List.mem_append.mp z).elim (a i) (b i))
  intro h
  have u : Pay 1 1 first16 := pay_fixed _ _
  have p : Pay 1 1 axis16 := by rw [axis_one]; exact .full _ rfl
  rw [codeDot,codeDot,read_one_now h (pay_fixed _ 1),read_one_now h u,read_one_now h p]

def twoSpot (i : Trio) : Weight1
  | .cons t .nil =>
    let q : Q := (if i.lo then exp .b else 0) + (if i.mid then 1 else 0)
    let a : Q := if i.lo ^^ i.hi then 1 else 0
    if t = 1 then q+a else if t = exp .b then a else 0

theorem exact_code (i : Trio) : codeDot (twoSpot i) = i := by
  rcases i with ⟨_|_,_|_,_|_⟩ <;> rfl

theorem three_for_future (b : Nat) (encode : Weight1 → Nat)
    (range : ∀ i, encode (twoSpot i) < 2^b)
    (sound : ∀ i j, encode (twoSpot i) = encode (twoSpot j) → sameFuture (twoSpot i) (twoSpot j) 1) :
    3 ≤ b := by
  have k : 8 ≤ 2^b := by
    apply bits_bound (fun i => encode (twoSpot (abc i))) (fun _ _ => range _)
    intro i hi j hj e
    have q := (code_complete _ _).mpr (sound _ _ e)
    rw [exact_code,exact_code] at q
    have a := congrArg num3 q
    rw [xyz_num,xyz_num] at a
    omega
  by_cases h : b ≤ 2
  · have t : 2^b ≤ 4 := Nat.pow_le_pow_right (by decide) h
    omega
  omega

end Xinghan.Marked
