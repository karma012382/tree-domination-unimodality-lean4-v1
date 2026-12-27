set_option genInjectivity false
set_option genCtorIdx false

namespace NatRing

theorem nmul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem nadd_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nadd_left_cancel {a b c : Nat} (h : a + b = a + c) : b = c := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ a ih => rw [Nat.succ_add, Nat.succ_add] at h; exact ih (Nat.succ.inj h)

theorem nadd_right_cancel {a b c : Nat} (h : a + c = b + c) : a = b := by
  rw [Nat.add_comm a, Nat.add_comm b] at h; exact nadd_left_cancel h

theorem nadd_sub_cancel (a b : Nat) : a + b - b = a := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ, Nat.succ_sub_succ]; exact ih

theorem nadd_sub_cancel_left (a b : Nat) : b + a - b = a := by
  rw [Nat.add_comm]; exact nadd_sub_cancel a b

theorem nsub_add_cancel {a b : Nat} (h : b ≤ a) : a - b + b = a := by
  obtain ⟨c, hc⟩ := Nat.le.dest h
  rw [← hc, nadd_sub_cancel_left, Nat.add_comm]

theorem nadd_sub_of_le {a b : Nat} (h : b ≤ a) : b + (a - b) = a := by
  rw [Nat.add_comm]; exact nsub_add_cancel h

theorem nle_of_mul_le {a b c : Nat} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b :=
  Nat.le_of_mul_le_mul_left h hc

theorem nmul_left_cancel {a b c : Nat} (hc : 0 < c) (h : c * a = c * b) : a = b :=
  Nat.le_antisymm (nle_of_mul_le hc (Nat.le_of_eq h)) (nle_of_mul_le hc (Nat.le_of_eq h.symm))

theorem npos_of_mul_pos_left {a b : Nat} (h : 0 < a * b) : 0 < a := by
  cases a with
  | zero => rw [Nat.zero_mul] at h; exact h
  | succ a => exact Nat.succ_pos a

theorem npos_of_mul_pos_right {a b : Nat} (h : 0 < a * b) : 0 < b := by
  rw [Nat.mul_comm] at h; exact npos_of_mul_pos_left h

theorem nsucc_ne_zero (n : Nat) : n + 1 ≠ 0 := fun h => Nat.noConfusion h

theorem nat_strong {p : Nat → Prop} (h : ∀ n, (∀ m, m < n → p m) → p n) (n : Nat) : p n := by
  have key : ∀ k m, m < k → p m := by
    intro k
    induction k with
    | zero => intro m hm; exact absurd hm (Nat.not_lt_zero _)
    | succ k ih =>
      intro m hm
      exact h m (fun l hl => ih l (Nat.lt_of_lt_of_le hl (Nat.le_of_lt_succ hm)))
  exact key (n+1) n (Nat.lt_succ_self n)

theorem nat_search (p : Nat → Prop) [DecidablePred p] (n : Nat) :
    (∃ m, m < n ∧ p m) ∨ (∀ m, m < n → ¬ p m) := by
  induction n with
  | zero => exact Or.inr (fun m hm => absurd hm (Nat.not_lt_zero _))
  | succ n ih =>
    cases ih with
    | inl h => obtain ⟨m, h1, h2⟩ := h; exact Or.inl ⟨m, Nat.lt_succ_of_lt h1, h2⟩
    | inr h =>
      by_cases hp : p n
      · exact Or.inl ⟨n, Nat.lt_succ_self n, hp⟩
      · refine Or.inr (fun m hm => ?_)
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hm) with
        | inl e => rw [e]; exact hp
        | inr l => exact h m l

theorem nat_least (p : Nat → Prop) [DecidablePred p] {n : Nat} (hn : p n) :
    ∃ m, m ≤ n ∧ p m ∧ ∀ l, l < m → ¬ p l := by
  induction n using nat_strong with
  | h n ih =>
    cases nat_search p n with
    | inl h =>
      obtain ⟨m, h1, h2⟩ := h
      obtain ⟨k, h3, h4, h5⟩ := ih m h1 h2
      exact ⟨k, Nat.le_trans h3 (Nat.le_of_lt h1), h4, h5⟩
    | inr h => exact ⟨n, Nat.le_refl n, hn, h⟩

theorem div_go_spec (y : Nat) (hy : 0 < y) : ∀ (fuel x : Nat) (h : x < fuel),
    ∃ r, r < y ∧ x = y * (Nat.div.go y hy fuel x h) + r := by
  intro fuel
  induction fuel with
  | zero => intro x h; exact absurd h (Nat.not_lt_zero _)
  | succ fuel ih =>
    intro x h
    show ∃ r, r < y ∧ x = y * (dite (y ≤ x) (fun _ => _ + 1) (fun _ => 0)) + r
    by_cases hx : y ≤ x
    · rw [dite_eq_left hx]
      obtain ⟨r, hr, e⟩ := ih (x - y) (Nat.div_rec_fuel_lemma hy hx h)
      refine ⟨r, hr, ?_⟩
      rw [Nat.mul_succ, Nat.add_right_comm, ← e]
      exact (nsub_add_cancel hx).symm
    · rw [dite_eq_right hx]
      exact ⟨x, Nat.lt_of_not_le hx, (Nat.zero_add x).symm⟩

theorem div_spec (x y : Nat) (hy : 0 < y) : ∃ r, r < y ∧ x = y * (x / y) + r := by
  have h := div_go_spec y hy (x+1) x (Nat.lt_succ_self x)
  have e : x / y = Nat.div.go y hy (x+1) x (Nat.lt_succ_self x) := by
    show Nat.div x y = _
    delta Nat.div
    exact dite_eq_left hy
  rw [e]; exact h

theorem quot_unique {y q q' r r' : Nat} (hr : r < y) (hr' : r' < y)
    (h : y * q + r = y * q' + r') : q = q' := by
  have aux : ∀ {q q' r r' : Nat}, r' < y → y * q + r = y * q' + r' → q ≤ q' := by
    intro q q' r r' hr' h
    cases Nat.lt_or_ge q' q with
    | inr h1 => exact h1
    | inl h1 =>
      exfalso
      have h2 : y * (q' + 1) ≤ y * q := Nat.mul_le_mul_left y h1
      have h3 : y * q' + r' < y * (q' + 1) := by
        rw [Nat.mul_succ]; exact Nat.add_lt_add_left hr' _
      have h4 : y * q' + r' < y * q + r :=
        Nat.lt_of_lt_of_le h3 (Nat.le_trans h2 (Nat.le_add_right _ _))
      rw [h] at h4
      exact Nat.lt_irrefl _ h4
  exact Nat.le_antisymm (aux hr' h) (aux hr h.symm)

theorem mul_div_self {g : Nat} (c : Nat) (hg : 0 < g) : g * c / g = c := by
  obtain ⟨r, hr, e⟩ := div_spec (g * c) g hg
  exact (quot_unique hg hr (by rw [Nat.add_zero]; exact e)).symm

theorem modCore_go_spec (y : Nat) (hy : 0 < y) : ∀ (fuel x : Nat) (h : x < fuel),
    ∃ q, x = y * q + Nat.modCore.go y hy fuel x h := by
  intro fuel
  induction fuel with
  | zero => intro x h; exact absurd h (Nat.not_lt_zero _)
  | succ fuel ih =>
    intro x h
    show ∃ q, x = y * q + (dite (y ≤ x) (fun _ => _) (fun _ => x))
    by_cases hx : y ≤ x
    · rw [dite_eq_left hx]
      obtain ⟨q, e⟩ := ih (x - y) (Nat.div_rec_fuel_lemma hy hx h)
      refine ⟨q+1, ?_⟩
      rw [Nat.mul_succ, Nat.add_right_comm, ← e]
      exact (nsub_add_cancel hx).symm
    · rw [dite_eq_right hx]
      exact ⟨0, (Nat.zero_add x).symm⟩

theorem mod_spec (x y : Nat) (hy : 0 < y) : ∃ q, x = y * q + x % y := by
  cases x with
  | zero => exact ⟨0, rfl⟩
  | succ n =>
    show ∃ q, n + 1 = y * q + (if y ≤ n + 1 then Nat.modCore (n+1) y else n + 1)
    by_cases h : y ≤ n + 1
    · rw [ite_eq_left h]
      have e : Nat.modCore (n+1) y = Nat.modCore.go y hy (n+1+1) (n+1) (Nat.lt_succ_self _) := by
        delta Nat.modCore
        exact dite_eq_left hy
      rw [e]; exact modCore_go_spec y hy _ _ _
    · rw [ite_eq_right h]; exact ⟨0, (Nat.zero_add _).symm⟩

theorem mod_unique {x y q r : Nat} (hr : r < y) (h : x = y * q + r) : x % y = r := by
  have hy : 0 < y := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  obtain ⟨q', e⟩ := mod_spec x y hy
  have h1 : y * q + r = y * q' + x % y := h.symm.trans e
  have h2 : q = q' := quot_unique hr (Nat.mod_lt x hy) h1
  rw [h2] at h1
  exact (nadd_left_cancel h1).symm

noncomputable def gaux : Nat → Nat → Nat → Nat
  | 0, _, n => n
  | f+1, m, n => if m = 0 then n else gaux f (n % m) m

theorem gaux_fuel : ∀ (f g m n : Nat), m < f → m < g → gaux f m n = gaux g m n
  | 0, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _+1, 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | f+1, g+1, m, n, hf, hg => by
    show (if m = 0 then n else gaux f (n % m) m) = (if m = 0 then n else gaux g (n % m) m)
    by_cases h : m = 0
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
      have hm : n % m < m := Nat.mod_lt _ (Nat.pos_of_ne_zero h)
      exact gaux_fuel f g _ _ (Nat.lt_of_lt_of_le hm (Nat.le_of_lt_succ hf))
        (Nat.lt_of_lt_of_le hm (Nat.le_of_lt_succ hg))

theorem gcd_eq_gaux (m n : Nat) : Nat.gcd m n = gaux (m+1) m n := by
  have key : ∀ (f m n : Nat) (h : m < f),
      WellFounded.Nat.fix.go (α := (_ : Nat) ×' Nat) (motive := fun _ => Nat) (fun x => x.1)
        (fun x a => if h : x.1 = 0 then x.2
          else a ⟨x.2 % x.1, x.1⟩ (Nat.mod_lt _ (Nat.pos_of_ne_zero h))) f ⟨m, n⟩ h
        = gaux f m n := by
    intro f
    induction f with
    | zero => intro m n h; exact absurd h (Nat.not_lt_zero _)
    | succ f ih =>
      intro m n h
      show (if h : m = 0 then n else _) = (if m = 0 then n else gaux f (n % m) m)
      by_cases hm : m = 0
      · rw [dite_eq_left hm, ite_eq_left hm]
      · rw [dite_eq_right hm, ite_eq_right hm]
        exact ih _ _ _
  have e : WellFounded.Nat.eager (m+1) = m+1 := WellFounded.Nat.eager_eq _
  have h2 : ∀ (k : Nat), k = m + 1 → gaux k m n = gaux (m+1) m n := by
    intro k hk; rw [hk]
  have h3 : m < WellFounded.Nat.eager (m+1) := by rw [e]; exact Nat.lt_succ_self m
  have h4 := (key _ m n h3).trans (h2 _ e)
  delta Nat.gcd Nat.gcd._unary WellFounded.Nat.fix
  exact h4

theorem gcd_zero_left (n : Nat) : Nat.gcd 0 n = n := gcd_eq_gaux 0 n

theorem gcd_step (m n : Nat) (h : 0 < m) : Nat.gcd m n = Nat.gcd (n % m) m := by
  rw [gcd_eq_gaux, gcd_eq_gaux]
  have hm : n % m < m := Nat.mod_lt _ h
  show (if m = 0 then n else gaux m (n % m) m) = _
  rw [ite_eq_right (Nat.ne_of_gt h)]
  exact gaux_fuel _ _ _ _ hm (Nat.lt_succ_self _)

theorem gcd_ind {p : Nat → Nat → Prop} (h0 : ∀ n, p 0 n)
    (h1 : ∀ m n, 0 < m → p (n % m) m → p m n) (m n : Nat) : p m n := by
  induction m using nat_strong generalizing n with
  | h m ih =>
    cases Nat.eq_zero_or_pos m with
    | inl h => rw [h]; exact h0 n
    | inr h => exact h1 m n h (ih _ (Nat.mod_lt _ h) m)

theorem ndvd_refl (a : Nat) : a ∣ a := ⟨1, (Nat.mul_one a).symm⟩

theorem ndvd_zero (a : Nat) : a ∣ 0 := ⟨0, rfl⟩

theorem ndvd_trans {a b c : Nat} (h1 : a ∣ b) (h2 : b ∣ c) : a ∣ c := by
  obtain ⟨x, hx⟩ := h1; obtain ⟨y, hy⟩ := h2
  exact ⟨x * y, by rw [hy, hx, nmul_assoc]⟩

theorem ndvd_mul_right (a b : Nat) : a ∣ a * b := ⟨b, rfl⟩

theorem ndvd_mul_left (a b : Nat) : a ∣ b * a := ⟨b, Nat.mul_comm b a⟩

theorem ndvd_add {a b c : Nat} (h1 : a ∣ b) (h2 : a ∣ c) : a ∣ b + c := by
  obtain ⟨x, hx⟩ := h1; obtain ⟨y, hy⟩ := h2
  exact ⟨x + y, by rw [hx, hy, Nat.mul_add]⟩

theorem nle_of_mul_add_le {a x y : Nat} (ha : 0 < a) {z : Nat} (h : a * x + z = a * y) : x ≤ y :=
  nle_of_mul_le ha (by rw [← h]; exact Nat.le_add_right _ _)

theorem ndvd_add_cancel {a b c : Nat} (h1 : a ∣ b) (h2 : a ∣ b + c) : a ∣ c := by
  obtain ⟨x, hx⟩ := h1; obtain ⟨y, hy⟩ := h2
  cases Nat.eq_zero_or_pos a with
  | inl h =>
    rw [h, Nat.zero_mul] at hx hy
    rw [hx, Nat.zero_add] at hy
    exact ⟨0, by rw [hy, Nat.mul_zero]⟩
  | inr h =>
    rw [hx] at hy
    obtain ⟨d, hd⟩ := Nat.le.dest (nle_of_mul_add_le h hy)
    rw [← hd, Nat.mul_add] at hy
    exact ⟨d, nadd_left_cancel hy⟩

theorem ndvd_le {a b : Nat} (h : a ∣ b) (hb : 0 < b) : a ≤ b := by
  obtain ⟨c, hc⟩ := h
  rw [hc] at hb ⊢
  calc a = a * 1 := (Nat.mul_one a).symm
    _ ≤ a * c := Nat.mul_le_mul_left a (npos_of_mul_pos_right hb)

theorem ndvd_antisymm {a b : Nat} (h1 : a ∣ b) (h2 : b ∣ a) : a = b := by
  cases Nat.eq_zero_or_pos a with
  | inl h =>
    rw [h] at h1 ⊢
    obtain ⟨x, hx⟩ := h1
    rw [hx, Nat.zero_mul]
  | inr h =>
    cases Nat.eq_zero_or_pos b with
    | inl h' =>
      rw [h'] at h2 ⊢
      obtain ⟨x, hx⟩ := h2
      rw [hx, Nat.zero_mul]
    | inr h' => exact Nat.le_antisymm (ndvd_le h1 h') (ndvd_le h2 h)

theorem gcd_dvd (m n : Nat) : Nat.gcd m n ∣ m ∧ Nat.gcd m n ∣ n := by
  induction m, n using gcd_ind with
  | h0 n => rw [gcd_zero_left]; exact ⟨ndvd_zero n, ndvd_refl n⟩
  | h1 m n h ih =>
    rw [gcd_step m n h]
    refine ⟨ih.2, ?_⟩
    obtain ⟨q, e⟩ := mod_spec n m h
    have h2 : Nat.gcd (n % m) m ∣ m * q + n % m :=
      ndvd_add (ndvd_trans ih.2 (ndvd_mul_right m q)) ih.1
    rw [← e] at h2; exact h2

theorem dvd_gcd {k m n : Nat} (h1 : k ∣ m) (h2 : k ∣ n) : k ∣ Nat.gcd m n := by
  induction m, n using gcd_ind with
  | h0 n => rw [gcd_zero_left]; exact h2
  | h1 m n h ih =>
    rw [gcd_step m n h]
    obtain ⟨q, e⟩ := mod_spec n m h
    rw [e] at h2
    exact ih (ndvd_add_cancel (ndvd_trans h1 (ndvd_mul_right m q)) h2) h1

theorem gcd_comm (m n : Nat) : Nat.gcd m n = Nat.gcd n m :=
  ndvd_antisymm (dvd_gcd (gcd_dvd m n).2 (gcd_dvd m n).1) (dvd_gcd (gcd_dvd n m).2 (gcd_dvd n m).1)

theorem gcd_mul_left {k : Nat} (hk : 0 < k) (m n : Nat) :
    Nat.gcd (k * m) (k * n) = k * Nat.gcd m n := by
  induction m, n using gcd_ind with
  | h0 n => rw [Nat.mul_zero, gcd_zero_left, gcd_zero_left]
  | h1 m n h ih =>
    rw [gcd_step m n h, gcd_step (k*m) (k*n) (Nat.mul_pos hk h), ← ih]
    have e : (k * n) % (k * m) = k * (n % m) := by
      obtain ⟨q, e⟩ := mod_spec n m h
      refine mod_unique (q := q) (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n h) hk) ?_
      rw [nmul_assoc, ← Nat.mul_add, ← e]
    rw [e]

theorem coprime_dvd {a b c : Nat} (h : Nat.gcd a b = 1) (hd : a ∣ b * c) : a ∣ c := by
  cases Nat.eq_zero_or_pos c with
  | inl hc => rw [hc]; exact ndvd_zero a
  | inr hc =>
    have h1 : a ∣ Nat.gcd (c * a) (c * b) :=
      dvd_gcd (ndvd_mul_left a c) (by rw [Nat.mul_comm c b]; exact hd)
    rw [gcd_mul_left hc, h, Nat.mul_one] at h1
    exact h1

theorem gcd_pos_right (m : Nat) {n : Nat} (hn : 0 < n) : 0 < Nat.gcd m n := by
  cases Nat.eq_zero_or_pos (Nat.gcd m n) with
  | inr h => exact h
  | inl h =>
    obtain ⟨x, hx⟩ := (gcd_dvd m n).2
    rw [h, Nat.zero_mul] at hx
    rw [hx] at hn; exact absurd hn (Nat.lt_irrefl 0)

theorem gcd_div_coprime (m : Nat) {n : Nat} (hn : 0 < n) :
    Nat.gcd (m / Nat.gcd m n) (n / Nat.gcd m n) = 1 := by
  have hg : 0 < Nat.gcd m n := gcd_pos_right m hn
  obtain ⟨x, hx⟩ := (gcd_dvd m n).1
  obtain ⟨y, hy⟩ := (gcd_dvd m n).2
  have e1 : m / Nat.gcd m n = x := by
    have h := mul_div_self x hg
    rw [← hx] at h; exact h
  have e2 : n / Nat.gcd m n = y := by
    have h := mul_div_self y hg
    rw [← hy] at h; exact h
  rw [e1, e2]
  have h1 : Nat.gcd m n * Nat.gcd x y = Nat.gcd m n * 1 := by
    rw [← gcd_mul_left hg, ← hx, ← hy, Nat.mul_one]
  exact nmul_left_cancel hg h1

theorem mul_div_cancel_dvd {g m : Nat} (hg : 0 < g) (h : g ∣ m) : g * (m / g) = m := by
  obtain ⟨x, hx⟩ := h
  rw [hx, mul_div_self x hg]

theorem gcd_one_right (n : Nat) : Nat.gcd n 1 = 1 :=
  ndvd_antisymm (gcd_dvd n 1).2 ⟨_, (Nat.one_mul _).symm⟩

abbrev fz {n : Nat} : Fin (n+1) := ⟨0, Nat.succ_pos n⟩

theorem fin_cases0 {n : Nat} (i : Fin (n+1)) : i = fz ∨ ∃ j : Fin n, i = j.succ :=
  match i with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨k+1, h⟩ => Or.inr ⟨⟨k, Nat.lt_of_succ_lt_succ h⟩, rfl⟩

theorem fz_ne_succ {n : Nat} (j : Fin n) : (fz : Fin (n+1)) ≠ j.succ := by
  intro h
  have h1 : (0 : Nat) = j.val + 1 := congrArg Fin.val h
  exact absurd h1 (Nat.ne_of_lt (Nat.succ_pos _))

theorem succ_ne_fz {n : Nat} (j : Fin n) : j.succ ≠ (fz : Fin (n+1)) := fun h => fz_ne_succ j h.symm

theorem fin_succ_inj {n : Nat} {i j : Fin n} (h : i.succ = j.succ) : i = j := by
  have h1 : i.val + 1 = j.val + 1 := congrArg Fin.val h
  exact Fin.ext (Nat.succ.inj h1)

theorem succ_ne_succ {n : Nat} {i j : Fin n} (h : i ≠ j) : i.succ ≠ j.succ :=
  fun e => h (fin_succ_inj e)

def fcons {α : Type} {n : Nat} (a : α) (f : Fin n → α) : Fin (n+1) → α
  | ⟨0, _⟩ => a
  | ⟨k+1, h⟩ => f ⟨k, Nat.lt_of_succ_lt_succ h⟩

theorem fcons_zero {α : Type} {n : Nat} (a : α) (f : Fin n → α) : fcons a f fz = a := rfl

theorem fcons_succ {α : Type} {n : Nat} (a : α) (f : Fin n → α) (i : Fin n) :
    fcons a f i.succ = f i := rfl

theorem fin_choice {α : Type} : ∀ {n : Nat} {p : Fin n → α → Prop},
    (∀ i, ∃ a, p i a) → ∃ f : Fin n → α, ∀ i, p i (f i)
  | 0, _, _ => ⟨fun i => i.elim0, fun i => i.elim0⟩
  | n+1, p, h => by
    obtain ⟨a, ha⟩ := h fz
    obtain ⟨f, hf⟩ := fin_choice (p := fun i a => p i.succ a) (fun i => h i.succ)
    refine ⟨fcons a f, fun i => ?_⟩
    cases fin_cases0 i with
    | inl e => rw [e]; exact ha
    | inr e => obtain ⟨j, e⟩ := e; rw [e]; exact hf j

theorem fin_or : ∀ {n : Nat} {p q : Fin n → Prop},
    (∀ i, p i ∨ q i) → (∀ i, p i) ∨ ∃ i, q i
  | 0, _, _, _ => Or.inl (fun i => i.elim0)
  | n+1, p, q, h => by
    cases h fz with
    | inr h0 => exact Or.inr ⟨_, h0⟩
    | inl h0 =>
      cases fin_or (p := fun i => p i.succ) (q := fun i => q i.succ) (fun i => h i.succ) with
      | inr h1 => obtain ⟨i, hi⟩ := h1; exact Or.inr ⟨_, hi⟩
      | inl h1 =>
        refine Or.inl (fun i => ?_)
        cases fin_cases0 i with
        | inl e => rw [e]; exact h0
        | inr e => obtain ⟨j, e⟩ := e; rw [e]; exact h1 j

theorem fin_em {n : Nat} (p : Fin n → Prop) [∀ i, Decidable (p i)] :
    (∀ i, p i) ∨ ∃ i, ¬ p i :=
  fin_or (fun i => Decidable.em (p i))

theorem fin_em' {n : Nat} (p : Fin n → Prop) [∀ i, Decidable (p i)] :
    (∃ i, p i) ∨ ∀ i, ¬ p i := by
  cases fin_or (p := fun i => ¬ p i) (q := p) (fun i => (Decidable.em (p i)).symm) with
  | inl h => exact Or.inr h
  | inr h => exact Or.inl h

def skip {n : Nat} (c : Fin (n+1)) (j : Fin n) : Fin (n+1) :=
  if j.val < c.val then ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ else j.succ

theorem skip_surj {n : Nat} (c i : Fin (n+1)) (h : i ≠ c) : ∃ j : Fin n, skip c j = i := by
  have hv : i.val ≠ c.val := fun e => h (Fin.ext e)
  cases Nat.lt_or_ge i.val c.val with
  | inl hl =>
    refine ⟨⟨i.val, Nat.lt_of_lt_of_le hl (Nat.le_of_lt_succ c.isLt)⟩, ?_⟩
    unfold skip
    rw [ite_eq_left hl]
  | inr hg =>
    have hlt : c.val < i.val := Nat.lt_of_le_of_ne hg (fun e => hv e.symm)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt))
    have hkn : k < n := Nat.lt_of_succ_lt_succ (by rw [← hk]; exact i.isLt)
    refine ⟨⟨k, hkn⟩, ?_⟩
    unfold skip
    have hn : ¬ (k < c.val) := by
      intro hc
      rw [hk] at hlt
      exact absurd (Nat.lt_of_lt_of_le hc (Nat.le_of_lt_succ hlt)) (Nat.lt_irrefl _)
    rw [ite_eq_right hn]
    exact Fin.ext hk.symm

theorem pigeon : ∀ {n m : Nat} (f : Fin m → Fin n), (∀ i j, f i = f j → i = j) → m ≤ n
  | 0, 0, _, _ => Nat.le_refl 0
  | 0, _+1, f, _ => (f fz).elim0
  | _+1, 0, _, _ => Nat.zero_le _
  | n+1, m+1, f, hf => by
    have h : ∀ i : Fin m, ∃ j : Fin n, skip (f fz) j = f i.succ :=
      fun i => skip_surj _ _ (fun e => succ_ne_fz i (hf _ _ e))
    obtain ⟨g, hg⟩ := fin_choice h
    refine Nat.succ_le_succ (pigeon g (fun i j e => ?_))
    refine fin_succ_inj (hf _ _ ?_)
    rw [← hg i, ← hg j, e]

end NatRing
