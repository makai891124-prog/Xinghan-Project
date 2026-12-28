import FifteenPetal

/-!
从一份值为一的证书拿掉一个圆点，试着把它放到别的薄片。
这些试读组成一个线性函数。回到原图，每个三价顶点上必有零条或两条边亮起。
当两片的读数不同，那个圆点可以改作一条新拉链。
-/

namespace Xinghan.Marked
open Q

variable {S E : Type} [DecidableEq S]

def pulse (s : List S) (ls : List (List S)) (d : S → Nat) (l : List S) :=
  doubled s (l::ls) d

theorem pulse_zero (s : List S) (ls : List (List S)) (d : S → Nat) :
    pulse s ls d [] = 0 := by
  simp only [pulse,doubled,gates,wire,zero_mul,read_zero]

theorem pulse_add (s : List S) (ls : List (List S)) (d : S → Nat) (a b : List S) :
    pulse s ls d (a++b) = pulse s ls d a + pulse s ls d b := by
  have e : gates ((a++b)::ls) = fun c => gates (a::ls) c + gates (b::ls) c := by
    funext c
    rw [gates,wire_join,spread,gates,gates]
  rw [pulse,pulse,pulse,doubled,doubled,doubled,e,read_add]

theorem pulse_cancel (s : List S) (ls : List (List S)) (d : S → Nat) (a : List S) :
    pulse s ls d (cancelSeeds a) = pulse s ls d a := by
  have e : gates (cancelSeeds a::ls) = gates (a::ls) := by
    funext c
    rw [gates,gates,cancel_wire]
  rw [pulse,pulse,doubled,doubled,e]

theorem pulse_dot {s : List S} (hs : s.Nodup) (ls : List (List S)) (d : S → Nat)
    {i : S} (h : i ∈ s) : pulse s ls d [i] = doubled s ls (raiseAt i d) := by
  rw [pulse,gate_expansion s hs _ (by simpa using h),aggregate,aggregate,add0]

omit [DecidableEq S] in
theorem sum_bit {A : Type} (l : List S) (f : S → A → Q) (u : A)
    (h : ∀ x ∈ l, Bit (f x u)) : Bit (aggregate l f u) := by
  induction l with
  | nil => exact Or.inl rfl
  | cons x l ih =>
    exact bit_add (h x List.mem_cons_self) (ih (fun i e => h i (List.mem_cons_of_mem _ e)))

theorem doubled_bit {s : List S} (hs : s.Nodup) {ls : List (List S)}
    (h : used s ls) (d : S → Nat) : Bit (doubled s ls d) := by
  induction ls generalizing d with
  | nil =>
    rw [doubled,show gates ([] : List (List S)) = fun _ => 1 from rfl,read_one,delta]
    split <;> simp [Bit]
  | cons a ls ih =>
    rw [gate_expansion _ hs _ (h _ List.mem_cons_self)]
    apply sum_bit
    exact fun i _ => ih (fun x b => h x (List.mem_cons_of_mem _ b)) _

theorem pulse_bit {s : List S} (hs : s.Nodup) {ls : List (List S)}
    (h : used s ls) (d : S → Nat) {l : List S} (m : ∀ i ∈ l, i ∈ s) :
    Bit (pulse s ls d l) := by
  apply doubled_bit hs _ d
  intro a b
  rcases List.mem_cons.mp b with rfl|b
  · exact m
  exact h a b

def pulseMask (s : List S) (ls : List (List S)) (d : S → Nat) (label : E → List S) :=
  fun e => (bits (pulse s ls d (label e))).1

theorem pulse_even {fs : List (Star E)} {label : E → List S} {ls : List (List S)}
    (h : fits fs label ls = true) (s : List S) (d : S → Nat) :
    EvenAt fs (pulseMask s ls d label) := by
  intro v m
  have r0 := List.all_eq_true.mp h v m
  simp only [Bool.and_eq_true,List.isEmpty_iff] at r0
  have t := r0.2
  have eq := pulse_cancel s ls d (label v.1 ++ label v.2.1 ++ label v.2.2)
  rw [t,pulse_zero,pulse_add,pulse_add] at eq
  have r := congrArg (fun x => (bits x).1) eq.symm
  simp only [qbits] at r
  exact r

theorem pulse_live {s : List S} {ls : List (List S)} {i : S} {d : S → Nat}
    (m : i ∈ s) (h : LiveFilm s ls (raiseAt i d))
    {a : List S} (u : ∀ j ∈ a, j ∈ s) (p : pulse s ls d a ≠ 0) :
    LiveFilm s (a::ls) d := by
  obtain ⟨hs,t,g,_⟩ := h
  refine ⟨hs,?_,?_,(bit_ne (pulse_bit hs t d u)).mp p⟩
  · intro l b
    rcases List.mem_cons.mp b with rfl|b
    · exact u
    exact t l b
  · rw [degreeZero,uses_raised _ hs m] at g
    rw [degreeZero,List.length_cons]
    omega

theorem zip_criterion {s : List S} {ls : List (List S)} {i : S} {d : S → Nat}
    (m : i ∈ s) (h : LiveFilm s ls (raiseAt i d))
    {a b : List S} (x : ∀ j ∈ a, j ∈ s) (y : ∀ j ∈ b, j ∈ s) :
    LiveFilm s ((a++b)::ls) d ↔ pulse s ls d a ≠ pulse s ls d b := by
  constructor
  · intro u e
    have p : pulse s ls d (a++b) = 1 := u.2.2.2
    rw [pulse_add,e,doubleQ] at p
    exact one_nz p.symm
  intro e
  apply pulse_live m h
  · intro j k
    exact (List.mem_append.mp k).elim (x j) (y j)
  rw [pulse_add]
  exact fun k => e ((add_eq_dark _ _).mp k)

end Xinghan.Marked
