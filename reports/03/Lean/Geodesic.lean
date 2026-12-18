import Std

/-!
Purely relational betweenness on binary profiles.
Q indexes the retained questions (delete zero-weight questions first).
No cost, ambient geometry, basis or probability law is assumed.
The positive results construct answer profiles; they neither create nor
presuppose physical sites realizing them in the original domain.
-/
namespace Geodesic
variable {Q T X : Type}

abbrev Profile (Q : Type) := Q → Bool
abbrev Domain (Q : Type) := Profile Q → Prop
abbrev Chord (Q : Type) := Profile Q × Profile Q

def bit (a b c : Bool) : Bool := if a = c then a else b

def med (x y z : Profile Q) : Profile Q := fun i => bit (x i) (y i) (z i)

def between (x p y : Profile Q) : Prop := ∀ i, x i = y i → p i = x i

def fits (e : Chord Q) (p : Profile Q) := between e.1 p e.2

/-- A conflict would force the proposed site to have both values at one column. -/
def compatible (e f : Chord Q) : Prop :=
  ∀ i, e.1 i = e.2 i → f.1 i = f.2 i → e.1 i = f.1 i

def alternating (a b c d : Profile Q) : Prop :=
  ∃ i, a i = c i ∧ b i = d i ∧ a i ≠ b i

def closed (S : Domain Q) : Prop :=
  ∀ a b c, S a → S b → S c → S (med a b c)

theorem bit_majority (a b c : Bool) :
    (a = b → bit a b c = a) ∧ (b = c → bit a b c = b) ∧
    (a = c → bit a b c = a) := by
  cases a <;> cases b <;> cases c <;> decide

theorem triangle_center (a b c : Profile Q) :
    between a (med a b c) b ∧ between b (med a b c) c ∧ between a (med a b c) c :=
  ⟨fun i => (bit_majority (a i) (b i) (c i)).1,
   fun i => (bit_majority (a i) (b i) (c i)).2.1,
   fun i => (bit_majority (a i) (b i) (c i)).2.2⟩

theorem center_unique {a b c p : Profile Q} (hab : between a p b)
    (hbc : between b p c) (hac : between a p c) : p = med a b c := by
  funext i
  have hm := bit_majority (a i) (b i) (c i)
  have split : a i = b i ∨ b i = c i ∨ a i = c i := by
    cases a i <;> cases b i <;> cases c i <;> decide
  rcases split with e|e|e
  · exact (hab i e).trans (hm.1 e).symm
  · exact (hbc i e).trans (hm.2.1 e).symm
  · exact (hac i e).trans (hm.2.2 e).symm

theorem shared_compatible {e f : Chord Q} {p : Profile Q}
    (he : fits e p) (hf : fits f p) : compatible e f :=
  fun i hx hy => (he i hx).symm.trans (hf i hy)

theorem median_fits {e f : Chord Q} (h : compatible e f) :
    fits e (med e.1 f.1 e.2) ∧ fits f (med e.1 f.1 e.2) := by
  refine ⟨(triangle_center e.1 f.1 e.2).2.2, ?_⟩
  intro i hi
  unfold med bit
  split
  · exact h i ‹_› hi
  · rfl

theorem pair_criterion (e f : Chord Q) :
    compatible e f ↔ ∃ p, fits e p ∧ fits f p :=
  ⟨fun h => ⟨_,median_fits h⟩,fun ⟨_,h,k⟩ => shared_compatible h k⟩

theorem diagonal_criterion (a b c d : Profile Q) :
    ¬ alternating a b c d ↔ ∃ p, between a p c ∧ between b p d := by
  change ¬ alternating a b c d ↔ ∃ p, fits (a,c) p ∧ fits (b,d) p
  rw [← pair_criterion]
  constructor
  · intro hn i h1 h2
    by_cases h : a i = b i
    · exact h
    · exact False.elim (hn ⟨i,h1,h2,h⟩)
  · rintro h ⟨i,h1,h2,h3⟩
    exact h3 (h i h1 h2)

/-- Reindex, repeat, forget or independently reverse the questions. -/
def recode (f : T → Q) (r : T → Bool) (x : Profile Q) : Profile T :=
  fun i => x (f i) ^^ r i

theorem natural (f : T → Q) (r : T → Bool) (a b c : Profile Q) :
    recode f r (med a b c) = med (recode f r a) (recode f r b) (recode f r c) := by
  funext i
  simp only [recode, med]
  cases a (f i) <;> cases b (f i) <;> cases c (f i) <;> cases r i <;> rfl

/-- A rule cannot simultaneously forget the cyclic starting corner and
commute with bit reversal on all admissible quadruples. The witness 0011
is carried to its reverse by a half turn. -/
theorem no_symmetric_selector :
    ¬ ∃ f : Bool → Bool → Bool → Bool → Bool,
      (∀ a b c d, (a ≠ c ∨ b ≠ d) → f a b c d = f c d a b) ∧
      (∀ a b c d, (a ≠ c ∨ b ≠ d) → f (!a) (!b) (!c) (!d) = !(f a b c d)) := by
  rintro ⟨f,hrot,hrev⟩
  have h := (hrot false false true true (by decide)).trans
    (hrev false false true true (by decide))
  cases hq : f false false true true <;> simp [hq] at h

/-- The median closure consists exactly of finite majority expressions. -/
inductive Hull (S : Domain Q) : Domain Q
  | old (x : Profile Q) : S x → Hull S x
  | join {x y z : Profile Q} : Hull S x → Hull S y → Hull S z → Hull S (med x y z)

theorem hull_closed (S : Domain Q) : closed (Hull S) :=
  fun _ _ _ => Hull.join

theorem hull_least {S R : Domain Q} (hr : closed R) (inc : ∀ x, S x → R x) :
    ∀ x, Hull S x → R x := by
  intro x hx
  induction hx with
  | old x h => exact inc x h
  | join _ _ _ ha hb hc => exact hr _ _ _ ha hb hc

/-- Supply one new site per ordered triple in a single extension. The
relation 'order' can specify the quadruples in cyclic order; the proof
also works for any prescribed set of quadruples. -/
def extend (read : X → Profile Q) : X ⊕ (X × X × X) → Profile Q
  | .inl x => read x
  | .inr (a,b,c) => med (read a) (read b) (read c)

theorem simultaneous (read : X → Profile Q) (order : X → X → X → X → Prop) :
    (∀ a b c d, order a b c d →
      ¬ alternating (read a) (read b) (read c) (read d)) ↔
    ((∀ x, extend read (.inl x) = read x) ∧
      ∀ a b c d, order a b c d →
        between (read a) (extend read (.inr (a,b,c))) (read c) ∧
        between (read b) (extend read (.inr (a,b,c))) (read d)) := by
  constructor
  · intro h
    refine ⟨fun _ => rfl,?_⟩
    intro a b c d ho
    have ex := (diagonal_criterion _ _ _ _).mp (h a b c d ho)
    exact median_fits ((pair_criterion (read a,read c) (read b,read d)).mpr ex)
  · rintro ⟨_,h⟩ a b c d ho
    exact (diagonal_criterion _ _ _ _).mpr ⟨_,h a b c d ho⟩

def valid (S : Domain Q) (es : List (Chord Q)) : Prop :=
  (∀ e ∈ es, S e.1 ∧ S e.2) ∧ (∀ e ∈ es, ∀ f ∈ es, compatible e f)

theorem restricted {S : Domain Q} {es fs : List (Chord Q)} (h : valid S es)
    (sub : ∀ e ∈ fs, e ∈ es) : valid S fs :=
  ⟨fun e he => h.1 e (sub e he),
   fun e he f hf => h.2 e (sub e he) f (sub f hf)⟩

/-- Two votes inside a chord interval force the result to stay there. -/
theorem two_votes (e : Chord Q) (a b c : Profile Q)
    (h : (fits e a ∧ fits e b) ∨ (fits e b ∧ fits e c) ∨ (fits e a ∧ fits e c)) :
    fits e (med a b c) := by
  intro i he
  have hm := bit_majority (a i) (b i) (c i)
  rcases h with ⟨ha,hb⟩|⟨hb,hc⟩|⟨ha,hc⟩
  · exact (hm.1 ((ha i he).trans (hb i he).symm)).trans (ha i he)
  · exact (hm.2.1 ((hb i he).trans (hc i he).symm)).trans (hb i he)
  · exact (hm.2.2 ((ha i he).trans (hc i he).symm)).trans (ha i he)

def realizes (S : Domain Q) (es : List (Chord Q)) : Prop :=
  ∃ p, S p ∧ ∀ e ∈ es, fits e p

/-- Finite Helly theorem for chord intervals. Merge the witnesses for
the three subfamilies obtained by omitting the first, second or third
chord. Each chord is satisfied by at least two of the three witnesses. -/
theorem finite_helly {S : Domain Q} (hc : closed S)
    (es : List (Chord Q)) (hn : es ≠ []) (hv : valid S es) : realizes S es := by
  suffices ∀ n, ∀ fs : List (Chord Q), fs.length ≤ n → fs ≠ [] → valid S fs →
      realizes S fs from this es.length es (Nat.le_refl _) hn hv
  intro n
  induction n with
  | zero =>
    intro fs hl hne _
    exact False.elim (hne (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)))
  | succ n ih =>
    intro fs hl hne hg
    match fs with
    | [] => exact False.elim (hne rfl)
    | [e] =>
      refine ⟨e.1,(hg.1 e (by simp)).1,?_⟩
      intro f hf
      have h : f = e := by simpa using hf
      subst f
      exact fun _ _ => rfl
    | [e,f] =>
      have he := hg.1 e (by simp)
      have hf := hg.1 f (by simp)
      have hh := median_fits (hg.2 e (by simp) f (by simp))
      refine ⟨_, hc _ _ _ he.1 hf.1 he.2, ?_⟩
      intro g h
      simp at h
      rcases h with rfl|rfl
      · exact hh.1
      · exact hh.2
    | e::f::g::tail =>
      simp only [List.length_cons] at hl
      obtain ⟨a,ha,ea⟩ := ih (f::g::tail) (by simp; omega) (by simp)
        (restricted hg (by simp; grind))
      obtain ⟨b,hb,eb⟩ := ih (e::g::tail) (by simp; omega) (by simp)
        (restricted hg (by simp; grind))
      obtain ⟨c,hd,ec⟩ := ih (e::f::tail) (by simp; omega) (by simp)
        (restricted hg (by simp; grind))
      refine ⟨_,hc _ _ _ ha hb hd,?_⟩
      intro k hk
      apply two_votes
      simp only [List.mem_cons] at hk
      rcases hk with rfl|rfl|rfl|hk
      · exact .inr (.inl ⟨eb _ (by simp),ec _ (by simp)⟩)
      · exact .inr (.inr ⟨ea _ (by simp),ec _ (by simp)⟩)
      · exact .inl ⟨ea _ (by simp),eb _ (by simp)⟩
      · exact .inl ⟨ea _ (by simp [hk]),eb _ (by simp [hk])⟩

theorem hull_helly {S : Domain Q} (es : List (Chord Q)) (hn : es ≠ [])
    (hv : valid S es) : realizes (Hull S) es :=
  finite_helly (hull_closed S) es hn
    ⟨fun e he => ⟨Hull.old _ (hv.1 e he).1,Hull.old _ (hv.1 e he).2⟩,hv.2⟩

/-- Requiring witnesses for every finite nonempty compatible family
is equivalent to closure under the coordinatewise majority operation. -/
theorem intrinsic_iff (S : Domain Q) :
    (∀ es, es ≠ [] → valid S es → realizes S es) ↔ closed S := by
  constructor
  · intro h a b c ha hb hc
    let es : List (Chord Q) := [(a,b),(b,c),(a,c)]
    have hf : ∀ e ∈ es, fits e (med a b c) := by
      have hh := triangle_center a b c
      simpa [es,fits] using hh
    have hv : valid S es :=
      ⟨by simp [es,ha,hb,hc], fun e he f he' => shared_compatible (hf e he) (hf f he')⟩
    obtain ⟨p,hp,hfit⟩ := h es (by simp [es]) hv
    have he : p = med a b c := center_unique (hfit (a,b) (by simp [es]))
      (hfit (b,c) (by simp [es])) (hfit (a,c) (by simp [es]))
    exact he ▸ hp
  · exact fun hc es hn hv => finite_helly hc es hn hv

/-- Four old profiles, each with one true coordinate. No old profile
witnesses the two diagonals although the all-false profile does. -/
def unitSite (i : Fin 4) : Profile (Fin 4) := fun j => decide (i = j)

theorem missing_site :
    ¬ alternating (unitSite 0) (unitSite 1) (unitSite 2) (unitSite 3) ∧
    (¬ ∃ i : Fin 4, between (unitSite 0) (unitSite i) (unitSite 2) ∧
                     between (unitSite 1) (unitSite i) (unitSite 3)) ∧
    between (unitSite 0) (fun _ => false) (unitSite 2) ∧
    between (unitSite 1) (fun _ => false) (unitSite 3) := by
  unfold alternating between unitSite
  decide

/-- Each of two majorities receives at least two of the same three
votes. Some one voter agrees on both coordinates. -/
theorem common_voter : ∀ a b c x y z : Bool,
    (a = bit a b c ∧ x = bit x y z) ∨
    (b = bit a b c ∧ y = bit x y z) ∨
    (c = bit a b c ∧ z = bit x y z) := by decide

theorem hull_pair {S : Domain Q} {p : Profile Q} (hp : Hull S p) (i j : Q) :
    ∃ x, S x ∧ x i = p i ∧ x j = p j := by
  induction hp with
  | old x hx => exact ⟨x,hx,rfl,rfl⟩
  | @join a b c _ _ _ ha hb hc =>
    rcases common_voter (a i) (b i) (c i) (a j) (b j) (c j) with h|h|h
    · obtain ⟨x,hx,hi,hj⟩ := ha
      exact ⟨x,hx,hi.trans h.1,hj.trans h.2⟩
    · obtain ⟨x,hx,hi,hj⟩ := hb
      exact ⟨x,hx,hi.trans h.1,hj.trans h.2⟩
    · obtain ⟨x,hx,hi,hj⟩ := hc
      exact ⟨x,hx,hi.trans h.1,hj.trans h.2⟩

theorem match_finitely {S : Domain Q} {p : Profile Q} (hne : ∃ x, S x)
    (hp : ∀ i j, ∃ x, S x ∧ x i = p i ∧ x j = p j)
    (is : List Q) : ∃ y, Hull S y ∧ ∀ i ∈ is, y i = p i := by
  suffices ∀ n, ∀ js : List Q, js.length ≤ n →
      ∃ y, Hull S y ∧ ∀ i ∈ js, y i = p i from this _ is (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro js h
    have hnil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    obtain ⟨x,hx⟩ := hne
    exact ⟨x,Hull.old _ hx,by simp [hnil]⟩
  | succ n ih =>
    intro js hl
    match js with
    | [] =>
      obtain ⟨x,hx⟩ := hne
      exact ⟨x,Hull.old _ hx,by simp⟩
    | [i] =>
      obtain ⟨x,hx,hi,_⟩ := hp i i
      exact ⟨x,Hull.old _ hx,by simp [hi]⟩
    | [i,j] =>
      obtain ⟨x,hx,hi,hj⟩ := hp i j
      exact ⟨x,Hull.old _ hx,by simp [hi,hj]⟩
    | i::j::k::tail =>
      simp only [List.length_cons] at hl
      obtain ⟨a,ha,ea⟩ := ih (j::k::tail) (by simp; omega)
      obtain ⟨b,hb,eb⟩ := ih (i::k::tail) (by simp; omega)
      obtain ⟨c,hc,ec⟩ := ih (i::j::tail) (by simp; omega)
      refine ⟨_,Hull.join ha hb hc,?_⟩
      intro q hq
      have hm := bit_majority (a q) (b q) (c q)
      simp only [List.mem_cons] at hq
      rcases hq with rfl|rfl|rfl|hq
      · have eq := eb _ (by exact List.mem_cons_self)
        exact (hm.2.1 (eq.trans (ec _ (by simp)).symm)).trans eq
      · have eq := ea _ (by exact List.mem_cons_self)
        exact (hm.2.2 (eq.trans (ec _ (by simp)).symm)).trans eq
      · have eq := ea q (by simp)
        exact (hm.1 (eq.trans (eb q (by simp)).symm)).trans eq
      · have eq := ea q (by simp [hq])
        exact (hm.1 (eq.trans (eb q (by simp [hq])).symm)).trans eq

/-- For a finite question list and nonempty original domain, the least
majority closure consists of all profiles consistent with every original
two-coordinate projection. Coordinates may coincide. -/
theorem hull_iff_pairs {S : Domain Q} (hne : ∃ x, S x) (all : List Q)
    (covers : ∀ i, i ∈ all) (p : Profile Q) :
    Hull S p ↔ ∀ i j, ∃ x, S x ∧ x i = p i ∧ x j = p j := by
  refine ⟨fun h => hull_pair h,?_⟩
  intro h
  obtain ⟨y,hy,hm⟩ := match_finitely hne h all
  have he : y = p := funext (fun i => hm i (covers i))
  exact he ▸ hy

end Geodesic
