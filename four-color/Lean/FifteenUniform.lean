import FifteenParityCode

/-!
任何相容表的任意一次补点，亮边总数必为偶数。
理由是每个有贡献的边赋值在每个端口恰好覆盖三个非零色。
先在所有端口数，再把同一条边的两个端口合起来，最后才对所有赋值求和。
-/

namespace Xinghan.Marked
open Q

variable {E S : Type}

def valuesQ : List E → (E → Q) → Q
  | [],_ => 0
  | a::l,f => f a + valuesQ l f

theorem values_parity (l : List E) (f : E → Q) (b : Q → Bool)
    (z : b 0 = false) (plus : ∀ x y, b (x+y) = (b x ^^ b y)) :
    (b (valuesQ l f)).toNat = l.countP (fun i => b (f i)) % 2 := by
  induction l with
  | nil => simp [valuesQ,z]
  | cons x l ih =>
    rw [valuesQ,plus,List.countP_cons]
    cases a : b (f x) <;> cases c : b (valuesQ l f) <;> simp [c] at ih <;> simp <;> omega

theorem length_ports (fs : List (Star E)) : (edges fs).length = 3*fs.length := by
  induction fs with
  | nil => rfl
  | cons v fs ih =>
    obtain ⟨a,b,c⟩ := v
    rw [edges,List.length_cons,List.length_cons,List.length_cons,List.length_cons,ih]
    omega

def twoHere (b : Q → Bool) :=
  ∀ x y z, x ≠ 0 → y ≠ 0 → z ≠ 0 → x+y+z=0 →
    (b x).toNat + (b y).toNat + (b z).toNat = 2

theorem two_bits : twoHere (fun x => (bits x).1) ∧ twoHere (fun x => (bits x).2) := by
  constructor <;> intro x y z <;>
    rcases x with _|(_|_|_) <;> rcases y with _|(_|_|_) <;>
    rcases z with _|(_|_|_) <;> decide

def allThree (fs : List (Star E)) (f : E → Q) :=
  ∀ v ∈ fs, f v.1 ≠ 0 ∧ f v.2.1 ≠ 0 ∧ f v.2.2 ≠ 0 ∧ f v.1 + f v.2.1 + f v.2.2 = 0

theorem count_ports {fs : List (Star E)} {f : E → Q} (h : allThree fs f)
    {b : Q → Bool} (t : twoHere b) :
    (edges fs).countP (fun i => b (f i)) = 2*fs.length := by
  induction fs with
  | nil => rfl
  | cons v fs ih =>
    obtain ⟨i,j,k⟩ := v
    obtain ⟨x,y,z,p⟩ := h (i,j,k) List.mem_cons_self
    have c := t _ _ _ x y z p
    change (b (f i)).toNat + (b (f j)).toNat + (b (f k)).toNat = 2 at c
    rw [edges,List.countP_cons,List.countP_cons,List.countP_cons,List.length_cons,
      ih (fun v m => h v (List.mem_cons_of_mem _ m))]
    cases g : b (f i) <;> cases u : b (f j) <;> cases v : b (f k) <;> simp [g,u,v] at c <;> simp <;> omega

theorem one_bit_total {fs : List (Star E)} {keys : List E} (p : (edges fs).Perm (keys++keys))
    {f : E → Q} (h : allThree fs f)
    (b : Q → Bool) (z : b 0 = false) (plus : ∀ x y, b (x+y) = (b x ^^ b y))
    (t : twoHere b) : b (valuesQ keys f) = false := by
  have e := count_ports h t
  rw [List.Perm.countP_eq _ p,List.countP_append] at e
  have a := p.length_eq
  rw [length_ports,List.length_append] at a
  have g := values_parity keys f b z plus
  cases k : b (valuesQ keys f)
  · rfl
  rw [k] at g
  simp only [Bool.toNat_true] at g
  omega

theorem colors_total {fs : List (Star E)} {keys : List E} (p : (edges fs).Perm (keys++keys))
    {f : E → Q} (h : allThree fs f) : valuesQ keys f = 0 := by
  have a := one_bit_total p h (fun x => (bits x).1) rfl (fun x y => congrArg Prod.fst (qbits x y)) two_bits.1
  have b := one_bit_total p h (fun x => (bits x).2) rfl (fun x y => congrArg Prod.snd (qbits x y)) two_bits.2
  exact bits_inj (Prod.ext a b)

variable [DecidableEq S]

theorem fits_colors {fs : List (Star E)} {label : E → List S} {ls : List (List S)}
    (h : fits fs label ls = true) {c : S → P} (g : gates ls c ≠ 0) :
    allThree fs (fun e => wire (label e) c) := by
  intro v m
  have t := List.all_eq_true.mp h v m
  simp only [Bool.and_eq_true,List.isEmpty_iff] at t
  obtain ⟨⟨⟨a,b⟩,p⟩,r⟩ := t
  refine ⟨usable_live g a,usable_live g b,usable_live g p,?_⟩
  rw [← wire_join,← wire_join,← cancel_wire,r]
  rfl

theorem values_pulse (keys : List E) (s : List S) (ls : List (List S))
    (d : S → Nat) (label : E → List S) :
    valuesQ keys (fun e => pulse s ls d (label e)) =
    read s (fun c => valuesQ keys (fun e => wire (label e) c) * gates ls c) (cupShift d) := by
  induction keys with
  | nil => simp only [valuesQ,zero_mul,read_zero]
  | cons i l ih =>
    rw [valuesQ,ih]
    simp only [valuesQ,spread,read_add,pulse,doubled,gates]

theorem pulse_total {fs : List (Star E)} {keys : List E} (p : (edges fs).Perm (keys++keys))
    {label : E → List S} {ls : List (List S)} (h : fits fs label ls = true) (s : List S)
    (d : S → Nat) : valuesQ keys (fun e => pulse s ls d (label e)) = 0 := by
  rw [values_pulse]
  have e : (fun c => valuesQ keys (fun i => wire (label i) c) * gates ls c) = fun _ => 0 := by
    funext c
    by_cases k : gates ls c = 0
    · rw [k,mul0]
    rw [colors_total p (fits_colors h k),zero_mul]
  rw [e,read_zero]

theorem even_lights {fs : List (Star E)} {keys : List E} (p : (edges fs).Perm (keys++keys))
    {label : E → List S} {ls : List (List S)} (h : fits fs label ls = true) (s : List S)
    (d : S → Nat) : (keys.filter (pulseMask s ls d label)).length % 2 = 0 := by
  have z := values_parity keys (fun e => pulse s ls d (label e)) (fun x => (bits x).1)
    rfl (fun x y => congrArg Prod.fst (qbits x y))
  rw [pulse_total p h,List.countP_eq_length_filter] at z
  exact z.symm

theorem dodeca_paired : (edges dodecaNet).Perm (List.range 30 ++ List.range 30) := by
  decide

theorem minimum_observations {T : Type} (l : List T) (f : T → Nat → Bool)
    (admissible : ∀ t ∈ l, ((List.range 30).filter (f t)).length % 2 = 0)
    (sep : ((List.range 30).map (address l f)).Nodup) :
    sixMaps.length ≤ l.length := by
  rw [six_exact.1]
  exact thirty_minimum l f sep admissible

theorem pulse_minimum {T : Type} (frames : List T)
    (basis : T → List S) (rows : T → List (List S)) (d : T → S → Nat)
    (label : T → Nat → List S) (h : ∀ t ∈ frames, fits dodecaNet (label t) (rows t) = true)
    (clear : ((List.range 30).map (address frames
      (fun t => pulseMask (basis t) (rows t) (d t) (label t)))).Nodup) :
    6 ≤ frames.length :=
  thirty_minimum _ _ clear (fun t m => even_lights dodeca_paired (h t m) _ _)

end Xinghan.Marked
