//! What the code generator hands over.

macro_rules! ids {
    ($($name:ident)*) => {
        $(#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name(pub u32);

        impl $name {
            pub fn index(self) -> usize {
                self.0 as usize
            }
        })*
    };
}

ids! { PieceId SymId }

/// The sections, in the order an image has them.
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Section {
    Text,
    Rodata,
    Trace,
    Data,
    Bss,
}

impl Section {
    pub const ALL: [Section; 5] = [
        Section::Text,
        Section::Rodata,
        Section::Trace,
        Section::Data,
        Section::Bss,
    ];

    /// What its linker symbols are called by, as `text` in `__text_start`.
    pub fn word(self) -> &'static str {
        match self {
            Section::Text => "text",
            Section::Rodata => "rodata",
            Section::Trace => "trace",
            Section::Data => "data",
            Section::Bss => "bss",
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Section::Text => ".text",
            Section::Rodata => ".rodata",
            Section::Trace => ".enr.trace",
            Section::Data => ".data",
            Section::Bss => ".bss",
        }
    }
}

/// One function, static or string: what is kept or dropped as a whole.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Piece {
    pub section: Section,
    pub align: u32,
    pub bytes: Vec<u8>,
    /// The zero bytes that follow; all of a piece of `.bss`.
    pub zeros: u64,
    pub relocs: Vec<Reloc>,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Reloc {
    pub offset: u32,
    pub kind: RelocKind,
    pub sym: SymId,
    pub addend: i64,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum RelocKind {
    /// 4 bytes, sign-extended by the instruction that has them.
    Abs32,
    Abs64,
    /// From the end of the field.
    Rel32,
    /// From the end of an instruction with this many bytes after the field.
    RipRel32 {
        trailing: u8,
    },
    /// 4 bytes from the start of the text.
    TextOff32,
}

impl RelocKind {
    pub fn bytes(self) -> usize {
        match self {
            RelocKind::Abs64 => 8,
            _ => 4,
        }
    }
}

/// What only the linker knows the address of.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum LinkerSym {
    Start(Section),
    End(Section),
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Place {
    Piece(PieceId, u32),
    Linker(LinkerSym),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymbolDef {
    pub name: String,
    pub place: Place,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Object {
    /// Those of one section keep this order in the image.
    pub pieces: Vec<Piece>,
    pub symbols: Vec<SymbolDef>,
    pub entry: SymId,
}
