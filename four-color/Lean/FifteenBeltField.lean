import FifteenBeltStep

/-!
四个读数的标定。先精确核对四盘上的三个固定点和单次试读，
再计算任意圈数上的中心和偏移。第四读数每隔两圈翻面。
-/

namespace Xinghan.Marked.Belt

def odd (t : Nat) := decide (t%2 = 1)
def phase (n t : Nat) := decide ((n+1-t)%4 < 2)
def active (b : Sector) := decide (b.val < 3)

def startLit (p : Bool) (b : Sector) : Sheet :=
  match b.val with
  | 0 => if p then [0] else [0,1,2]
  | 1 => [0]
  | 2 => [2,3]
  | _ => [0,1,3]

def signal (p : Bool) (b : Sector) := foldX fun i => decide (i ∈ startLit p b)

theorem start_prices (p : Bool) (b : Sector) (i : Nat) (m : i ∈ disks 0) :
    (bits (coefficient (disks 0) (bands p b 0) (raiseAt i blank))).1 =
      decide (i ∈ startLit p b) := by
  have v : ∀ f : Bool, ∀ j : Sector, ∀ x ∈ disks 0,
      (bits (coefficient (disks 0) (bands f j 0) (raiseAt x blank))).1 =
        decide (x ∈ startLit f j) := by decide
  exact v _ _ _ m

theorem original (p : Bool) (b : Sector) (k : Nat) {l : Sheet} (h : l ⊆ disks 0) :
    ray p b k l = signal p b l := by
  rw [ray_old p b (Nat.zero_le k) h]
  exact prices_extend (disks_simple _) (band_used p b _) (grade p b _)
    (start_prices p b) _ (fun _ v => h v)

def gap : Nat → Sheet
  | 0 => D
  | t+1 => [t+4]

def center : Nat → Sheet
  | 0 => []
  | t+1 => center t ++ gap t

theorem gap_uses {t n : Nat} (e : t ≤ n) : gap t ⊆ disks n := by
  cases t with
  | zero => exact widen (n:=0) (by decide) e
  | succ t =>
    intro i b
    simp only [gap,List.mem_singleton] at b
    rw [disks_bd]; omega

theorem center_uses {t n : Nat} (e : t ≤ n+1) : center t ⊆ disks n := by
  induction t with
  | zero => simp [center]
  | succ t ih =>
    rw [center,List.append_subset]
    exact ⟨ih (by omega),gap_uses (by omega)⟩

theorem gap_reads (p : Bool) (b : Sector) {t n : Nat} (e : t ≤ n) :
    ray p b n (gap t) = active b := by
  cases t with
  | zero =>
    rw [gap,original p b n (by decide)]
    have v : ∀ j : Bool, ∀ i : Sector, signal j i D = active i := by decide
    exact v p b
  | succ t =>
    rw [ray_old p b e (gap_uses (Nat.le_refl _)),gap,ray_new,
        original p b t (by decide),original p b t (by decide)]
    have v : ∀ j : Bool, ∀ i : Sector, (signal j i U ^^ signal j i V) = active i := by decide
    exact v p b

theorem odd_succ (t : Nat) : odd (t+1) = !odd t := by
  rw [Bool.eq_iff_iff]
  simp [odd]
  omega

theorem center_reads (p : Bool) (b : Sector) {t n : Nat} (e : t ≤ n+1) :
    ray p b n (center t) = (active b && odd t) := by
  induction t with
  | zero => rw [ray,center,hit_nil]; simp [odd]
  | succ t ih =>
    have a (x y : Sheet) : ray p b n (x++y) = (ray p b n x ^^ ray p b n y) := hit_add ..
    rw [center,a,ih (by omega),gap_reads p b (by omega),odd_succ]
    cases active b <;> cases odd t <;> rfl

def initial (p : Bool) (b : Sector) : Sector :=
  if b.val == 1 || (b.val == 3 && !p) then 1 else 0
def clockwise (c : Sector) : Sector := ⟨(c.val+1)%4,Nat.mod_lt _ (by decide)⟩
def forward (c : Sector) (a : Bool) := if odd c.val == a then c else clockwise c
def path (n : Nat) (b : Sector) : Nat → Sector
  | 0 => initial (phase n 0) b
  | t+1 => if active b then path n b t else forward (path n b t) (!phase n (t+1))

def offset (c j : Sector) : Sheet :=
  if j = c then U else if j = clockwise (clockwise c) then V else []

def atRing (n : Nat) (b : Sector) (t : Nat) (j : Sector) :=
  center t ++ offset (path n b t) j

theorem moves (n : Nat) (b : Sector) (t : Nat) :
    path n b (t+1) = path n b t ∨ path n b (t+1) = clockwise (path n b t) := by
  rw [path]; unfold forward; split
  · exact .inl rfl
  split
  · exact .inl rfl
  exact .inr rfl

theorem phases (n : Nat) (b : Sector) (t : Nat) :
    if active b then path n b t = initial (phase n 0) b
    else odd (path n b t).val = !phase n t := by
  induction t with
  | zero =>
    have v : ∀ p : Bool, ∀ i : Sector, if active i then initial p i = initial p i
        else odd (initial p i).val = !p := by decide
    exact v _ _
  | succ t ih =>
    rw [path]; split
    next e => simp only [e,ite_true] at ih ⊢; exact ih
    next _ =>
      have v : ∀ c : Sector, ∀ a : Bool, odd (forward c a).val = a := by decide
      exact v _ _

theorem off_base (c j : Sector) : offset c j ⊆ disks 0 := by
  unfold offset; split
  · decide
  split <;> decide

def spot (b : Sector) (a : Bool) (j : Sector) :=
  if active b then decide (j = b) else a ^^ odd j.val

theorem offset_reads (n : Nat) (b : Sector) (t : Nat) (j : Sector) :
    ray (phase n 0) b n (offset (path n b t) j) = spot b (phase n t) j := by
  rw [original _ _ _ (off_base ..)]
  have base : ∀ p a : Bool, ∀ i c r : Sector,
      (if active i then c = initial p i else odd c.val = !a) →
      signal p i (offset c r) = spot i a r := by decide
  exact base _ _ _ _ _ (phases n b t)

theorem ring_reads {n t : Nat} (b : Sector) (j : Sector) (m : t ≤ n) :
    ray (phase n 0) b n (atRing n b t j) = ((active b && odd t) ^^ spot b (phase n t) j) := by
  have a (x y : Sheet) : ray (phase n 0) b n (x++y) =
      (ray (phase n 0) b n x ^^ ray (phase n 0) b n y) := hit_add ..
  rw [atRing,a,offset_reads,center_reads _ _ (by omega)]

end Xinghan.Marked.Belt
