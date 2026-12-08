//! Conversions between byte offsets and LSP positions.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Encoding {
    Utf8,
    Utf16,
}

pub struct LineIndex<'a> {
    text: &'a str,
    starts: Vec<u32>,
    enc: Encoding,
}

impl<'a> LineIndex<'a> {
    pub fn new(text: &'a str, enc: Encoding) -> LineIndex<'a> {
        let mut starts = vec![0u32];
        for (i, b) in text.bytes().enumerate() {
            if b == b'\n' {
                starts.push(i as u32 + 1);
            }
        }
        LineIndex { text, starts, enc }
    }

    /// Byte offset → (line, character).
    pub fn position(&self, offset: u32) -> (u32, u32) {
        let offset = offset.min(self.text.len() as u32);
        let line = match self.starts.binary_search(&offset) {
            Ok(l) => l,
            Err(l) => l - 1,
        };
        let start = self.starts[line] as usize;
        let mut end = offset as usize;
        while !self.text.is_char_boundary(end) {
            end -= 1;
        }
        let seg = &self.text[start..end];
        let col = match self.enc {
            Encoding::Utf8 => seg.len() as u32,
            Encoding::Utf16 => seg.chars().map(|c| c.len_utf16() as u32).sum(),
        };
        (line as u32, col)
    }

    /// (line, character) → byte offset (clamped to the line).
    pub fn offset(&self, line: u32, character: u32) -> u32 {
        let Some(&start) = self.starts.get(line as usize) else {
            return self.text.len() as u32;
        };
        let line_end = self
            .starts
            .get(line as usize + 1)
            .map(|&e| e as usize - 1)
            .unwrap_or(self.text.len());
        let line_text = &self.text[start as usize..line_end];
        let mut units = 0u32;
        for (i, c) in line_text.char_indices() {
            if units >= character || (c == '\r' && i + 1 == line_text.len()) {
                return start + i as u32;
            }
            units += match self.enc {
                Encoding::Utf8 => c.len_utf8() as u32,
                Encoding::Utf16 => c.len_utf16() as u32,
            };
        }
        start + line_text.len() as u32
    }
}

/// Length of a string in the given encoding's units.
pub fn str_units(s: &str, enc: Encoding) -> u32 {
    match enc {
        Encoding::Utf8 => s.len() as u32,
        Encoding::Utf16 => s.chars().map(|c| c.len_utf16() as u32).sum(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn utf16_roundtrip() {
        let text = "local s = \"héllo 😀\"\nprint(s)\n";
        let li = LineIndex::new(text, Encoding::Utf16);
        let off = text.find("print").unwrap() as u32;
        assert_eq!(li.position(off), (1, 0));
        let q = text.rfind('"').unwrap() as u32;
        let (l, c) = li.position(q);
        assert_eq!((l, c), (0, 19));
        assert_eq!(li.offset(l, c), q);
        assert_eq!(li.offset(0, 1000), text.find('\n').unwrap() as u32);
    }
}
